/* Independent planar_code filter implementing M5 common baseline + Lean-proved M6 pruning filters.
 *
 * Scope & Soundness Boundary:
 * - This tool is an *independent class and pruning filter* over `>>planar_code<<` streams
 *   (e.g., from `plantri -p -f7` or `plantri_md5 -p -f7`).
 * - It does NOT generate graphs and does NOT verify enumeration completeness of `plantri`.
 * - Every pruning predicate corresponds 1-to-1 to a Lean 4 theorem proved in
 *   `TammesContactGraphs/GlobalOpt/M6*.lean` on `[propext, Classical.choice, Quot.sound]`:
 *     - A1(i): `admissible_deg3_neighbor_at_most_one_edge` (M6Pruning.lean)
 *     - A1(ii): `admissible_deg3_at_most_one_triangle` (M6Pruning.lean)
 *     - A3: `no_adjacent_deg5_in_rhombus` (M6Pruning.lean)
 *     - A4: `no_tri_quad_only_vertex_of_weight_le_five`, `forbidden_local_patterns_A4` (M6Pruning.lean)
 *     - B1: `tammes17_interval_split_two_pi_div_seven` (M6IntervalAndEuler.lean) -- max_face 6 vs 7
 *     - C1a: `activeMap_euler_degree_face_identities` (M6IntervalAndEuler.lean) -- Z consistency audit
 *
 * Usage:
 *   independent_class_filter_m6 [--max-face 6|7|both] [--k K] [--no-rattler] [--json] [--verbose]
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

#define MAXN 64
#define MAXDEG 5

typedef struct {
    uint64_t baseline_geom;     /* simple, deg in [3,5], 3-conn, Euler=2, faces in [3, max_face] */
    uint64_t baseline;          /* baseline_geom + M5 rattler rule (k==0 || f6+f7 >= 1) */
    uint64_t fail_rattler;      /* passed baseline_geom, failed M5 rattler rule */
    uint64_t c1a_anomalies;     /* baseline graphs violating C1a Z Euler identities (must be 0) */

    /* Individual M6 pruning pass counts (among `baseline` graphs) */
    uint64_t pass_a1_edge;      /* A1(i): deg-3 neighbor-edge <= 1 */
    uint64_t pass_a1_tri;       /* A1(ii): deg-3 incident triangles <= 1 */
    uint64_t pass_a1;           /* A1(i) && A1(ii) */
    uint64_t pass_a3;           /* A3: no adjacent deg-5 on 4-faces */
    uint64_t pass_a4;           /* A4: no tri/quad-only vertex with inc3 + 2*inc4 <= 5 */
    uint64_t pass_all;          /* A1 && A3 && A4 */

    /* Exact 8-cell Venn breakdown of (a1, a3, a4) among `baseline` graphs.
     * Index bit 0 = a1_pass, bit 1 = a3_pass, bit 2 = a4_pass. */
    uint64_t venn[8];

    /* Check that A1(i) => A1(ii) never fails (anomalies must be 0) */
    uint64_t a1_implication_anomalies;

    /* Breakdown by max face size (among `baseline_geom` for parity with independent_class_filter.c) */
    uint64_t geom_triquad;      /* max_f <= 4 */
    uint64_t geom_pent;         /* max_f == 5 */
    uint64_t geom_hex;          /* max_f == 6 */
    uint64_t geom_hept;         /* max_f == 7 */
} StratumStats;

static int is_3conn(int n, const uint8_t deg[MAXN], const uint8_t nbr[MAXN][MAXN]) {
    if (n < 4) return 0;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            uint8_t vis[MAXN];
            memset(vis, 0, (size_t)n);
            int q[MAXN], qh = 0, qt = 0;
            int start = (u == 0) ? ((v == 1) ? 2 : 1) : 0;
            vis[u] = 1;
            vis[v] = 1;
            vis[start] = 1;
            q[qt++] = start;
            int cnt = 1;
            while (qh < qt) {
                int x = q[qh++];
                for (int k = 0; k < deg[x]; ++k) {
                    int y = nbr[x][k];
                    if (!vis[y]) {
                        vis[y] = 1;
                        q[qt++] = y;
                        ++cnt;
                    }
                }
            }
            if (cnt != n - 2) return 0;
        }
    }
    return 1;
}

static int check_c1a_identities(
    int64_t n, int64_t e, int64_t f,
    int64_t n3, int64_t n4, int64_t n5,
    int64_t f3, int64_t f4, int64_t f5, int64_t f6, int64_t f7)
{
    if (n != n3 + n4 + n5) return 0;
    if (2 * e != 3 * n3 + 4 * n4 + 5 * n5) return 0;
    if (2 * e != 3 * f3 + 4 * f4 + 5 * f5 + 6 * f6 + 7 * f7) return 0;
    if (f != f3 + f4 + f5 + f6 + f7) return 0;
    if (n - e + f != 2) return 0;
    if (2 * f != 4 + 2 * n - n3 + n5) return 0;
    if (2 * f6 + 3 * f7 + f5 - f3 != n3 - n5 - 8) return 0;
    if (3 * f3 + 2 * f4 + f5 - f7 != 12 + 2 * n4 + 4 * n5) return 0;
    return 1;
}

static void record_stratum(
    StratumStats *st,
    int max_f,
    int k_rattlers,
    int use_rattler_rule,
    int f6, int f7,
    int c1a_ok,
    int a1_edge_ok, int a1_tri_ok,
    int a3_ok, int a4_ok)
{
    st->baseline_geom++;
    if (max_f <= 4) st->geom_triquad++;
    else if (max_f == 5) st->geom_pent++;
    else if (max_f == 6) st->geom_hex++;
    else st->geom_hept++;

    if (use_rattler_rule && k_rattlers > 0 && (f6 + f7) == 0) {
        st->fail_rattler++;
        return;
    }
    st->baseline++;
    if (!c1a_ok) st->c1a_anomalies++;
    if (a1_edge_ok && !a1_tri_ok) st->a1_implication_anomalies++;

    int a1_ok = a1_edge_ok && a1_tri_ok;
    if (a1_edge_ok) st->pass_a1_edge++;
    if (a1_tri_ok) st->pass_a1_tri++;
    if (a1_ok) st->pass_a1++;
    if (a3_ok) st->pass_a3++;
    if (a4_ok) st->pass_a4++;
    if (a1_ok && a3_ok && a4_ok && c1a_ok) st->pass_all++;

    int mask = (a1_ok ? 1 : 0) | (a3_ok ? 2 : 0) | (a4_ok ? 4 : 0);
    st->venn[mask]++;
}

static void print_stratum_json(const char *label, int max_face, const StratumStats *st, int trailing_comma) {
    printf("    \"%s\": {\n", label);
    printf("      \"max_face\": %d,\n", max_face);
    printf("      \"baseline_geom\": %llu,\n", (unsigned long long)st->baseline_geom);
    printf("      \"baseline\": %llu,\n", (unsigned long long)st->baseline);
    printf("      \"fail_rattler\": %llu,\n", (unsigned long long)st->fail_rattler);
    printf("      \"c1a_anomalies\": %llu,\n", (unsigned long long)st->c1a_anomalies);
    printf("      \"a1_implication_anomalies\": %llu,\n", (unsigned long long)st->a1_implication_anomalies);
    printf("      \"pass_a1_edge\": %llu,\n", (unsigned long long)st->pass_a1_edge);
    printf("      \"pass_a1_tri\": %llu,\n", (unsigned long long)st->pass_a1_tri);
    printf("      \"pass_a1\": %llu,\n", (unsigned long long)st->pass_a1);
    printf("      \"pass_a3\": %llu,\n", (unsigned long long)st->pass_a3);
    printf("      \"pass_a4\": %llu,\n", (unsigned long long)st->pass_a4);
    printf("      \"pass_all\": %llu,\n", (unsigned long long)st->pass_all);
    printf("      \"geom_breakdown\": {\"triquad\": %llu, \"pent\": %llu, \"hex\": %llu, \"hept\": %llu},\n",
           (unsigned long long)st->geom_triquad, (unsigned long long)st->geom_pent,
           (unsigned long long)st->geom_hex, (unsigned long long)st->geom_hept);
    printf("      \"venn_a1_a3_a4\": [%llu, %llu, %llu, %llu, %llu, %llu, %llu, %llu]\n",
           (unsigned long long)st->venn[0], (unsigned long long)st->venn[1],
           (unsigned long long)st->venn[2], (unsigned long long)st->venn[3],
           (unsigned long long)st->venn[4], (unsigned long long)st->venn[5],
           (unsigned long long)st->venn[6], (unsigned long long)st->venn[7]);
    printf("    }%s\n", trailing_comma ? "," : "");
}

int main(int argc, char **argv) {
    int mode_max_face = 0; /* 0 = both (6 and 7), 6 = max_face 6 only, 7 = max_face 7 only */
    int explicit_k = -1;   /* -1 = auto (17 - n if n <= 17 else 0) */
    int use_rattler = 1;
    int json_out = 0;
    int verbose = 0;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--max-face") == 0 && i + 1 < argc) {
            ++i;
            if (strcmp(argv[i], "6") == 0) mode_max_face = 6;
            else if (strcmp(argv[i], "7") == 0) mode_max_face = 7;
            else if (strcmp(argv[i], "both") == 0) mode_max_face = 0;
            else {
                fprintf(stderr, "invalid --max-face value: %s (expected 6, 7, or both)\n", argv[i]);
                return 2;
            }
        } else if (strcmp(argv[i], "--k") == 0 && i + 1 < argc) {
            explicit_k = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--no-rattler") == 0) {
            use_rattler = 0;
        } else if (strcmp(argv[i], "--json") == 0) {
            json_out = 1;
        } else if (strcmp(argv[i], "--verbose") == 0) {
            verbose = 1;
        } else {
            fprintf(stderr, "unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    int hard_max_face = (mode_max_face == 6) ? 6 : 7;

    char hdr[15];
    if (fread(hdr, 1, 15, stdin) != 15 || memcmp(hdr, ">>planar_code<<", 15) != 0) {
        fprintf(stderr, "invalid planar_code header\n");
        return 2;
    }

    uint64_t total_input = 0;
    uint64_t fail_simple_or_deg = 0;
    uint64_t fail_face = 0;
    uint64_t fail_euler = 0;
    uint64_t fail_3conn = 0;
    uint64_t inc_sum_anomalies = 0;

    StratumStats st6, st7;
    memset(&st6, 0, sizeof(st6));
    memset(&st7, 0, sizeof(st7));

    int seen_n = -1;
    int mixed_n = 0;

    int ch;
    while ((ch = getchar()) != EOF) {
        int n = ch;
        if (n <= 0 || n >= MAXN) {
            fprintf(stderr, "unexpected n=%d\n", n);
            return 2;
        }
        if (seen_n < 0) seen_n = n;
        else if (seen_n != n) mixed_n = 1;

        uint8_t deg[MAXN];
        uint8_t nbr[MAXN][MAXN];
        uint64_t adj_mask[MAXN];
        memset(deg, 0, (size_t)n);
        memset(adj_mask, 0, (size_t)n * sizeof(uint64_t));

        int simple_deg_ok = 1;
        int sum_deg = 0;
        for (int i = 0; i < n; ++i) {
            int d = 0, x;
            while ((x = getchar()) != EOF && x != 0) {
                if (x > n) {
                    fprintf(stderr, "neighbor index %d out of range for n=%d\n", x, n);
                    return 2;
                }
                int v = x - 1;
                if (v == i) simple_deg_ok = 0; /* self-loop */
                if ((adj_mask[i] & (1ULL << v)) != 0) simple_deg_ok = 0; /* parallel edge */
                adj_mask[i] |= (1ULL << v);
                if (d < MAXN) nbr[i][d] = (uint8_t)v;
                ++d;
            }
            if (x == EOF) {
                fprintf(stderr, "unexpected EOF\n");
                return 2;
            }
            deg[i] = (uint8_t)d;
            sum_deg += d;
            if (d < 3 || d > MAXDEG) simple_deg_ok = 0;
        }
        ++total_input;

        if (!simple_deg_ok || (sum_deg % 2) != 0) {
            ++fail_simple_or_deg;
            continue;
        }

        /* Verify undirected symmetry */
        int sym_ok = 1;
        for (int u = 0; u < n && sym_ok; ++u) {
            for (int k = 0; k < deg[u]; ++k) {
                int v = nbr[u][k];
                if ((adj_mask[v] & (1ULL << u)) == 0) sym_ok = 0;
            }
        }
        if (!sym_ok) {
            ++fail_simple_or_deg;
            continue;
        }

        int e = sum_deg / 2;

        /* Walk faces from rotation system, recording per-vertex incidence & A3 check */
        uint8_t used[MAXN][MAXDEG];
        uint8_t inc_f[MAXN][8];
        for (int i = 0; i < n; ++i) {
            memset(used[i], 0, deg[i]);
            memset(inc_f[i], 0, 8);
        }

        int f_cnt[8] = {0};
        int f_total = 0;
        int max_f = 0;
        int face_ok = 1;
        int a3_ok = 1;

        for (int u = 0; u < n && face_ok; ++u) {
            for (int idx = 0; idx < deg[u]; ++idx) {
                if (used[u][idx]) continue;
                int f_verts[8];
                int cur_u = u, cur_idx = idx, flen = 0;
                while (!used[cur_u][cur_idx]) {
                    used[cur_u][cur_idx] = 1;
                    if (flen < 8) f_verts[flen] = cur_u;
                    int v = nbr[cur_u][cur_idx];
                    int pos = -1;
                    for (int t = 0; t < deg[v]; ++t) {
                        if (nbr[v][t] == cur_u) { pos = t; break; }
                    }
                    if (pos < 0) { face_ok = 0; break; }
                    cur_idx = (pos == 0) ? (deg[v] - 1) : (pos - 1);
                    cur_u = v;
                    ++flen;
                    if (flen > hard_max_face) { face_ok = 0; break; }
                }
                if (!face_ok || flen < 3 || cur_u != u || cur_idx != idx) {
                    face_ok = 0;
                    break;
                }
                f_cnt[flen]++;
                f_total++;
                if (flen > max_f) max_f = flen;

                for (int t = 0; t < flen; ++t) {
                    inc_f[f_verts[t]][flen]++;
                }
                if (flen == 4) {
                    /* A3: check all 4 boundary edges (f_verts[t], f_verts[(t+1)%4]) */
                    for (int t = 0; t < 4; ++t) {
                        int a = f_verts[t];
                        int b = f_verts[(t + 1) & 3];
                        if (deg[a] == 5 && deg[b] == 5) {
                            a3_ok = 0;
                        }
                    }
                }
            }
        }
        if (!face_ok) {
            ++fail_face;
            continue;
        }
        if (n - e + f_total != 2) {
            ++fail_euler;
            continue;
        }
        if (!is_3conn(n, deg, nbr)) {
            ++fail_3conn;
            continue;
        }

        /* Degree distribution & per-vertex incidence sum sanity check */
        int n3 = 0, n4 = 0, n5 = 0;
        int inc_ok = 1;
        for (int i = 0; i < n; ++i) {
            if (deg[i] == 3) ++n3;
            else if (deg[i] == 4) ++n4;
            else if (deg[i] == 5) ++n5;
            int s = inc_f[i][3] + inc_f[i][4] + inc_f[i][5] + inc_f[i][6] + inc_f[i][7];
            if (s != deg[i]) inc_ok = 0;
        }
        if (!inc_ok) ++inc_sum_anomalies;

        /* C1a: integer Euler-degree-face identities */
        int c1a_ok = inc_ok && check_c1a_identities(
            n, e, f_total, n3, n4, n5,
            f_cnt[3], f_cnt[4], f_cnt[5], f_cnt[6], f_cnt[7]);

        /* A1(i): deg-3 neighbor-edge <= 1, and A1(ii): deg-3 incident triangles <= 1 */
        int a1_edge_ok = 1;
        int a1_tri_ok = 1;
        for (int v = 0; v < n; ++v) {
            if (deg[v] == 3) {
                int a = nbr[v][0], b = nbr[v][1], c = nbr[v][2];
                int ne = 0;
                if ((adj_mask[a] & (1ULL << b)) != 0) ++ne;
                if ((adj_mask[b] & (1ULL << c)) != 0) ++ne;
                if ((adj_mask[a] & (1ULL << c)) != 0) ++ne;
                if (ne > 1) a1_edge_ok = 0;
                if (inc_f[v][3] > 1) a1_tri_ok = 0;
            }
        }

        /* A4: if all incident faces of v are 3- or 4-gons, require inc3 + 2*inc4 > 5 */
        int a4_ok = 1;
        for (int v = 0; v < n; ++v) {
            if (inc_f[v][3] + inc_f[v][4] == deg[v]) {
                if (inc_f[v][3] + 2 * inc_f[v][4] <= 5) {
                    a4_ok = 0;
                }
            }
        }

        int k_rattlers = (explicit_k >= 0) ? explicit_k : ((n <= 17) ? (17 - n) : 0);

        if (verbose) {
            fprintf(stderr,
                "graph#%llu n=%d E=%d F=%d n3=%d n4=%d n5=%d f3=%d f4=%d f5=%d f6=%d f7=%d "
                "max_f=%d k=%d c1a=%d a1_edge=%d a1_tri=%d a3=%d a4=%d\n",
                (unsigned long long)total_input, n, e, f_total, n3, n4, n5,
                f_cnt[3], f_cnt[4], f_cnt[5], f_cnt[6], f_cnt[7],
                max_f, k_rattlers, c1a_ok, a1_edge_ok, a1_tri_ok, a3_ok, a4_ok);
        }

        if ((mode_max_face == 0 || mode_max_face == 6) && max_f <= 6) {
            record_stratum(&st6, max_f, k_rattlers, use_rattler,
                           f_cnt[6], 0, c1a_ok, a1_edge_ok, a1_tri_ok, a3_ok, a4_ok);
        }
        if (mode_max_face == 0 || mode_max_face == 7) {
            record_stratum(&st7, max_f, k_rattlers, use_rattler,
                           f_cnt[6], f_cnt[7], c1a_ok, a1_edge_ok, a1_tri_ok, a3_ok, a4_ok);
        }
    }

    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    double cpu_sec = (double)ru.ru_utime.tv_sec + (double)ru.ru_utime.tv_usec * 1e-6
                   + (double)ru.ru_stime.tv_sec + (double)ru.ru_stime.tv_usec * 1e-6;

    if (json_out) {
        printf("{\n");
        printf("  \"n\": %d,\n", mixed_n ? -1 : seen_n);
        printf("  \"k\": %d,\n", (explicit_k >= 0) ? explicit_k : ((seen_n >= 0 && seen_n <= 17 && !mixed_n) ? (17 - seen_n) : -1));
        printf("  \"use_rattler_rule\": %s,\n", use_rattler ? "true" : "false");
        printf("  \"total_input\": %llu,\n", (unsigned long long)total_input);
        printf("  \"fail_simple_or_deg\": %llu,\n", (unsigned long long)fail_simple_or_deg);
        printf("  \"fail_face\": %llu,\n", (unsigned long long)fail_face);
        printf("  \"fail_euler\": %llu,\n", (unsigned long long)fail_euler);
        printf("  \"fail_3conn\": %llu,\n", (unsigned long long)fail_3conn);
        printf("  \"inc_sum_anomalies\": %llu,\n", (unsigned long long)inc_sum_anomalies);
        printf("  \"filter_cpu_sec\": %.6f,\n", cpu_sec);
        printf("  \"strata\": {\n");
        if (mode_max_face == 0) {
            print_stratum_json("max_face_6", 6, &st6, 1);
            print_stratum_json("max_face_7", 7, &st7, 0);
        } else if (mode_max_face == 6) {
            print_stratum_json("max_face_6", 6, &st6, 0);
        } else {
            print_stratum_json("max_face_7", 7, &st7, 0);
        }
        printf("  }\n");
        printf("}\n");
    } else {
        printf("total_input=%llu filter_cpu_sec=%.6f inc_sum_anomalies=%llu\n",
               (unsigned long long)total_input, cpu_sec, (unsigned long long)inc_sum_anomalies);
        if (mode_max_face == 0 || mode_max_face == 6) {
            printf("[max_face=6] baseline_geom=%llu baseline=%llu pass_a1=%llu (edge=%llu tri=%llu) pass_a3=%llu pass_a4=%llu pass_all=%llu c1a_anom=%llu\n",
                   (unsigned long long)st6.baseline_geom, (unsigned long long)st6.baseline,
                   (unsigned long long)st6.pass_a1, (unsigned long long)st6.pass_a1_edge,
                   (unsigned long long)st6.pass_a1_tri, (unsigned long long)st6.pass_a3,
                   (unsigned long long)st6.pass_a4, (unsigned long long)st6.pass_all,
                   (unsigned long long)st6.c1a_anomalies);
        }
        if (mode_max_face == 0 || mode_max_face == 7) {
            printf("[max_face=7] baseline_geom=%llu baseline=%llu pass_a1=%llu (edge=%llu tri=%llu) pass_a3=%llu pass_a4=%llu pass_all=%llu c1a_anom=%llu\n",
                   (unsigned long long)st7.baseline_geom, (unsigned long long)st7.baseline,
                   (unsigned long long)st7.pass_a1, (unsigned long long)st7.pass_a1_edge,
                   (unsigned long long)st7.pass_a1_tri, (unsigned long long)st7.pass_a3,
                   (unsigned long long)st7.pass_a4, (unsigned long long)st7.pass_all,
                   (unsigned long long)st7.c1a_anomalies);
        }
    }

    if (inc_sum_anomalies > 0 || st6.c1a_anomalies > 0 || st7.c1a_anomalies > 0 ||
        st6.a1_implication_anomalies > 0 || st7.a1_implication_anomalies > 0) {
        fprintf(stderr, "ERROR: invariant anomaly detected!\n");
        return 3;
    }
    return 0;
}
