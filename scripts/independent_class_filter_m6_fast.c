/* Fast independent planar_code filter implementing M5 common baseline + Lean-proved M6 pruning filters.
 *
 * Scope & Soundness Boundary:
 * - Independent verification & filtering tool over `>>planar_code<<` streams.
 * - Preserves 100% mathematical equivalence with `scripts/independent_class_filter_m6.c`
 *   (the unoptimized audit reference implementation).
 * - Two explicit operating modes:
 *     - `--mode production` (default): early-exit evaluation order
 *         (simple/deg -> A1(i) on bitsets -> face-walk + max_face + rattler + A3 + A4 ->
 *          Euler + C1a + A1(ii) -> exact bitset 3-connectivity ONLY on survivors).
 *     - `--mode audit`: full M5 baseline + exact 8-cell Venn breakdown + full anomaly checks
 *         (identical JSON schema and counts to `independent_class_filter_m6.c`, accelerated
 *          with buffered I/O and bitset 3-connectivity).
 * - Optional `--emit-survivors PATH` writes surviving `>>planar_code<<` records (for the selected
 *   `--max-face 6` or `7`; when `--max-face both`, emits `max_face=7` survivors) for exact
 *   graph-by-graph canonical verification.
 *
 * Every pruning predicate corresponds 1-to-1 to a Lean 4 theorem proved in
 * `TammesContactGraphs/GlobalOpt/M6*.lean` on `[propext, Classical.choice, Quot.sound]`:
 *   - A1(i): `admissible_deg3_neighbor_at_most_one_edge` (M6Pruning.lean)
 *   - A1(ii): `admissible_deg3_at_most_one_triangle` (M6Pruning.lean)
 *   - A3: `no_adjacent_deg5_in_rhombus` (M6Pruning.lean)
 *   - A4: `no_tri_quad_only_vertex_of_weight_le_five`, `forbidden_local_patterns_A4` (M6Pruning.lean)
 *   - B1: `tammes17_interval_split_two_pi_div_seven` (M6IntervalAndEuler.lean)
 *   - C1a: `activeMap_euler_degree_face_identities` (M6IntervalAndEuler.lean)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>

#define MAXN 64
#define MAXDEG 5
#define IOBUF_SIZE (1 << 20)

typedef struct {
    uint64_t baseline_geom;
    uint64_t baseline;
    uint64_t fail_rattler;
    uint64_t c1a_anomalies;
    uint64_t pass_a1_edge;
    uint64_t pass_a1_tri;
    uint64_t pass_a1;
    uint64_t pass_a3;
    uint64_t pass_a4;
    uint64_t pass_all;
    uint64_t venn[8];
    uint64_t a1_implication_anomalies;
    uint64_t geom_triquad;
    uint64_t geom_pent;
    uint64_t geom_hex;
    uint64_t geom_hept;
} StratumStats;

/* Fast buffered reader over stdin */
typedef struct {
    unsigned char buf[IOBUF_SIZE];
    size_t pos;
    size_t len;
} FastReader;

static inline int fr_getc(FastReader *fr) {
    if (fr->pos >= fr->len) {
        fr->len = fread(fr->buf, 1, IOBUF_SIZE, stdin);
        fr->pos = 0;
        if (fr->len == 0) return EOF;
    }
    return (int)fr->buf[fr->pos++];
}

static int fr_read_exact(FastReader *fr, void *dst, size_t n) {
    unsigned char *p = (unsigned char *)dst;
    for (size_t i = 0; i < n; ++i) {
        int c = fr_getc(fr);
        if (c == EOF) return 0;
        p[i] = (unsigned char)c;
    }
    return 1;
}

/* Exact 3-connectivity test using 64-bit bitmask BFS (n <= 64). */
static int is_3conn_bitset(int n, const uint64_t adj_mask[MAXN]) {
    if (n < 4) return 0;
    const uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int u = 0; u < n; ++u) {
        const uint64_t mask_u = all & ~(1ULL << u);
        for (int v = u + 1; v < n; ++v) {
            const uint64_t allowed = mask_u & ~(1ULL << v);
            const int start = (u == 0) ? ((v == 1) ? 2 : 1) : 0;
            uint64_t vis = 1ULL << start;
            uint64_t frontier = vis;
            while (frontier) {
                uint64_t next = 0;
                uint64_t f = frontier;
                while (f) {
                    int x = __builtin_ctzll(f);
                    f &= (f - 1ULL);
                    next |= adj_mask[x];
                }
                frontier = (next & allowed) & ~vis;
                vis |= frontier;
            }
            if (vis != allowed) return 0;
        }
    }
    return 1;
}

static inline int check_c1a_identities(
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

static void record_stratum_audit(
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
    int explicit_k = -1;
    int use_rattler = 1;
    int json_out = 0;
    int audit_mode = 0;    /* 0 = production (early-exit), 1 = audit (full M5 baseline + Venn) */
    const char *emit_path = NULL;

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
        } else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
            ++i;
            if (strcmp(argv[i], "production") == 0) audit_mode = 0;
            else if (strcmp(argv[i], "audit") == 0) audit_mode = 1;
            else {
                fprintf(stderr, "invalid --mode value: %s (expected production or audit)\n", argv[i]);
                return 2;
            }
        } else if (strcmp(argv[i], "--k") == 0 && i + 1 < argc) {
            explicit_k = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--no-rattler") == 0) {
            use_rattler = 0;
        } else if (strcmp(argv[i], "--json") == 0) {
            json_out = 1;
        } else if (strcmp(argv[i], "--emit-survivors") == 0 && i + 1 < argc) {
            emit_path = argv[++i];
        } else {
            fprintf(stderr, "unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    int hard_max_face = (mode_max_face == 6) ? 6 : 7;

    FastReader *fr = (FastReader *)malloc(sizeof(FastReader));
    if (!fr) {
        fprintf(stderr, "out of memory\n");
        return 2;
    }
    fr->pos = 0;
    fr->len = 0;

    char hdr[15];
    if (!fr_read_exact(fr, hdr, 15) || memcmp(hdr, ">>planar_code<<", 15) != 0) {
        fprintf(stderr, "invalid planar_code header\n");
        free(fr);
        return 2;
    }

    FILE *emit_fp = NULL;
    if (emit_path) {
        emit_fp = (strcmp(emit_path, "-") == 0) ? stdout : fopen(emit_path, "wb");
        if (!emit_fp) {
            fprintf(stderr, "failed to open emit-survivors path: %s\n", emit_path);
            free(fr);
            return 2;
        }
        if (fwrite(">>planar_code<<", 1, 15, emit_fp) != 15) {
            fprintf(stderr, "failed to write planar_code header\n");
            if (emit_fp != stdout) fclose(emit_fp);
            free(fr);
            return 2;
        }
    }

    uint64_t total_input = 0;
    uint64_t fail_simple_or_deg = 0;
    uint64_t fail_face = 0;
    uint64_t fail_euler = 0;
    uint64_t fail_3conn = 0;
    uint64_t inc_sum_anomalies = 0;

    /* Production early-exit funnel counters */
    uint64_t reject_early_a1 = 0;
    uint64_t reject_early_a3 = 0;
    uint64_t reject_early_rattler = 0;
    uint64_t reject_early_a4 = 0;
    uint64_t checked_3conn = 0;

    StratumStats st6, st7;
    memset(&st6, 0, sizeof(st6));
    memset(&st7, 0, sizeof(st7));

    int seen_n = -1;
    int mixed_n = 0;

    unsigned char raw_rec[1 + MAXN * (MAXN + 1)];

    int ch;
    while ((ch = fr_getc(fr)) != EOF) {
        int n = ch;
        if (n <= 0 || n >= MAXN) {
            fprintf(stderr, "unexpected n=%d\n", n);
            if (emit_fp && emit_fp != stdout) fclose(emit_fp);
            free(fr);
            return 2;
        }
        if (seen_n < 0) seen_n = n;
        else if (seen_n != n) mixed_n = 1;

        size_t raw_len = 0;
        if (emit_fp) raw_rec[raw_len++] = (unsigned char)n;

        uint8_t deg[MAXN];
        uint8_t nbr[MAXN][MAXDEG];
        uint64_t adj_mask[MAXN];
        int simple_deg_ok = 1;
        int sum_deg = 0;

        for (int i = 0; i < n; ++i) {
            uint64_t mask = 0;
            int d = 0, x;
            while ((x = fr_getc(fr)) != EOF && x != 0) {
                if (x > n) {
                    fprintf(stderr, "neighbor index %d out of range for n=%d\n", x, n);
                    if (emit_fp && emit_fp != stdout) fclose(emit_fp);
                    free(fr);
                    return 2;
                }
                if (emit_fp && raw_len < sizeof(raw_rec)) raw_rec[raw_len++] = (unsigned char)x;
                int v = x - 1;
                uint64_t bit = 1ULL << v;
                if (v == i || (mask & bit)) simple_deg_ok = 0;
                mask |= bit;
                if (d < MAXDEG) nbr[i][d] = (uint8_t)v;
                ++d;
            }
            if (x == EOF) {
                fprintf(stderr, "unexpected EOF\n");
                if (emit_fp && emit_fp != stdout) fclose(emit_fp);
                free(fr);
                return 2;
            }
            if (emit_fp && raw_len < sizeof(raw_rec)) raw_rec[raw_len++] = 0;
            deg[i] = (uint8_t)d;
            adj_mask[i] = mask;
            sum_deg += d;
            if (d < 3 || d > MAXDEG) simple_deg_ok = 0;
        }
        ++total_input;

        if (!simple_deg_ok || (sum_deg & 1) != 0) {
            ++fail_simple_or_deg;
            continue;
        }

        /* Verify undirected symmetry */
        int sym_ok = 1;
        for (int u = 0; u < n; ++u) {
            uint64_t ubit = 1ULL << u;
            int du = deg[u];
            for (int k = 0; k < du; ++k) {
                if ((adj_mask[nbr[u][k]] & ubit) == 0) {
                    sym_ok = 0;
                    break;
                }
            }
            if (!sym_ok) break;
        }
        if (!sym_ok) {
            ++fail_simple_or_deg;
            continue;
        }

        int e = sum_deg >> 1;
        int k_rattlers = (explicit_k >= 0) ? explicit_k : ((n <= 17) ? (17 - n) : 0);

        /* Production early-exit #1: A1(i) on bitsets BEFORE face-walking!
         * Soundness: A1(i) is a pure graph-structure check independent of face-walking. */
        int a1_edge_ok = 1;
        if (!audit_mode) {
            for (int v = 0; v < n; ++v) {
                if (deg[v] == 3) {
                    int a = nbr[v][0], b = nbr[v][1], c = nbr[v][2];
                    int ne_ab = (adj_mask[a] >> b) & 1ULL;
                    int ne_bc = (adj_mask[b] >> c) & 1ULL;
                    int ne_ac = (adj_mask[a] >> c) & 1ULL;
                    if (ne_ab + ne_bc + ne_ac > 1) {
                        a1_edge_ok = 0;
                        break;
                    }
                }
            }
            if (!a1_edge_ok) {
                ++reject_early_a1;
                continue;
            }
        }

        /* Walk faces from rotation system, recording per-vertex incidence & A3 check */
        uint8_t used[MAXN][MAXDEG];
        uint8_t inc_f[MAXN][8];
        memset(used, 0, (size_t)n * MAXDEG);
        memset(inc_f, 0, (size_t)n * 8);

        int f_cnt[8] = {0};
        int f_total = 0;
        int max_f = 0;
        int face_ok = 1;
        int a3_ok = 1;

        for (int u = 0; u < n && face_ok; ++u) {
            int du = deg[u];
            for (int idx = 0; idx < du; ++idx) {
                if (used[u][idx]) continue;
                int f_verts[8];
                int cur_u = u, cur_idx = idx, flen = 0;
                while (!used[cur_u][cur_idx]) {
                    used[cur_u][cur_idx] = 1;
                    f_verts[flen] = cur_u;
                    int v = nbr[cur_u][cur_idx];
                    int dv = deg[v];
                    int pos = -1;
                    for (int t = 0; t < dv; ++t) {
                        if (nbr[v][t] == cur_u) { pos = t; break; }
                    }
                    if (pos < 0) { face_ok = 0; break; }
                    cur_idx = (pos == 0) ? (dv - 1) : (pos - 1);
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
                if (flen == 4 && a3_ok) {
                    for (int t = 0; t < 4; ++t) {
                        int a = f_verts[t];
                        int b = f_verts[(t + 1) & 3];
                        if (deg[a] == 5 && deg[b] == 5) {
                            a3_ok = 0;
                            break;
                        }
                    }
                    if (!audit_mode && !a3_ok) {
                        break;
                    }
                }
            }
            if (!audit_mode && !a3_ok) break;
        }
        if (!audit_mode && !a3_ok) {
            ++reject_early_a3;
            continue;
        }
        if (!face_ok) {
            ++fail_face;
            continue;
        }
        if (n - e + f_total != 2) {
            ++fail_euler;
            continue;
        }

        if (!audit_mode) {
            /* Production early-exit #2: rattler rule for hard_max_face */
            if (use_rattler && k_rattlers > 0) {
                int big_faces = (hard_max_face == 6) ? f_cnt[6] : (f_cnt[6] + f_cnt[7]);
                if (big_faces == 0) {
                    ++reject_early_rattler;
                    continue;
                }
            }

            /* Production early-exit #3: A4 */
            int a4_ok = 1;
            for (int v = 0; v < n; ++v) {
                int i3 = inc_f[v][3];
                int i4 = inc_f[v][4];
                if (i3 + i4 == deg[v] && i3 + 2 * i4 <= 5) {
                    a4_ok = 0;
                    break;
                }
            }
            if (!a4_ok) {
                ++reject_early_a4;
                continue;
            }

            /* Exact 3-connectivity check on surviving candidates ONLY */
            ++checked_3conn;
            if (!is_3conn_bitset(n, adj_mask)) {
                ++fail_3conn;
                continue;
            }

            /* Full invariant & A1(ii) / C1a audit on every survivor */
            int n3 = 0, n4 = 0, n5 = 0;
            int inc_ok = 1;
            int a1_tri_ok = 1;
            for (int i = 0; i < n; ++i) {
                if (deg[i] == 3) {
                    ++n3;
                    if (inc_f[i][3] > 1) a1_tri_ok = 0;
                } else if (deg[i] == 4) {
                    ++n4;
                } else if (deg[i] == 5) {
                    ++n5;
                }
                int s = inc_f[i][3] + inc_f[i][4] + inc_f[i][5] + inc_f[i][6] + inc_f[i][7];
                if (s != deg[i]) inc_ok = 0;
            }
            if (!inc_ok) ++inc_sum_anomalies;

            int c1a_ok = inc_ok && check_c1a_identities(
                n, e, f_total, n3, n4, n5,
                f_cnt[3], f_cnt[4], f_cnt[5], f_cnt[6], f_cnt[7]);

            int emitted = 0;
            if ((mode_max_face == 0 || mode_max_face == 6) && max_f <= 6) {
                if (!use_rattler || k_rattlers == 0 || f_cnt[6] > 0) {
                    if (!c1a_ok) st6.c1a_anomalies++;
                    if (!a1_tri_ok) st6.a1_implication_anomalies++;
                    if (a1_tri_ok && c1a_ok) {
                        st6.pass_all++;
                        if (mode_max_face == 6) emitted = 1;
                    }
                }
            }
            if (mode_max_face == 0 || mode_max_face == 7) {
                if (!c1a_ok) st7.c1a_anomalies++;
                if (!a1_tri_ok) st7.a1_implication_anomalies++;
                if (a1_tri_ok && c1a_ok) {
                    st7.pass_all++;
                    emitted = 1;
                }
            }
            if (emit_fp && emitted) {
                if (fwrite(raw_rec, 1, raw_len, emit_fp) != raw_len) {
                    fprintf(stderr, "failed to write survivor planar_code\n");
                    if (emit_fp != stdout) fclose(emit_fp);
                    free(fr);
                    return 2;
                }
            }
        } else {
            /* Audit mode: exact parity with independent_class_filter_m6.c */
            ++checked_3conn;
            if (!is_3conn_bitset(n, adj_mask)) {
                ++fail_3conn;
                continue;
            }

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

            int c1a_ok = inc_ok && check_c1a_identities(
                n, e, f_total, n3, n4, n5,
                f_cnt[3], f_cnt[4], f_cnt[5], f_cnt[6], f_cnt[7]);

            a1_edge_ok = 1;
            int a1_tri_ok = 1;
            for (int v = 0; v < n; ++v) {
                if (deg[v] == 3) {
                    int a = nbr[v][0], b = nbr[v][1], c = nbr[v][2];
                    int ne_cnt = ((adj_mask[a] >> b) & 1ULL)
                               + ((adj_mask[b] >> c) & 1ULL)
                               + ((adj_mask[a] >> c) & 1ULL);
                    if (ne_cnt > 1) a1_edge_ok = 0;
                    if (inc_f[v][3] > 1) a1_tri_ok = 0;
                }
            }

            int a4_ok = 1;
            for (int v = 0; v < n; ++v) {
                if (inc_f[v][3] + inc_f[v][4] == deg[v]) {
                    if (inc_f[v][3] + 2 * inc_f[v][4] <= 5) {
                        a4_ok = 0;
                    }
                }
            }

            int emitted = 0;
            if ((mode_max_face == 0 || mode_max_face == 6) && max_f <= 6) {
                uint64_t prev_all = st6.pass_all;
                record_stratum_audit(&st6, max_f, k_rattlers, use_rattler,
                                     f_cnt[6], 0, c1a_ok, a1_edge_ok, a1_tri_ok, a3_ok, a4_ok);
                if (mode_max_face == 6 && st6.pass_all > prev_all) emitted = 1;
            }
            if (mode_max_face == 0 || mode_max_face == 7) {
                uint64_t prev_all = st7.pass_all;
                record_stratum_audit(&st7, max_f, k_rattlers, use_rattler,
                                     f_cnt[6], f_cnt[7], c1a_ok, a1_edge_ok, a1_tri_ok, a3_ok, a4_ok);
                if (st7.pass_all > prev_all) emitted = 1;
            }
            if (emit_fp && emitted) {
                if (fwrite(raw_rec, 1, raw_len, emit_fp) != raw_len) {
                    fprintf(stderr, "failed to write survivor planar_code\n");
                    if (emit_fp != stdout) fclose(emit_fp);
                    free(fr);
                    return 2;
                }
            }
        }
    }

    if (emit_fp && emit_fp != stdout) fclose(emit_fp);
    free(fr);

    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    double cpu_sec = (double)ru.ru_utime.tv_sec + (double)ru.ru_utime.tv_usec * 1e-6
                   + (double)ru.ru_stime.tv_sec + (double)ru.ru_stime.tv_usec * 1e-6;
    long peak_rss_bytes = ru.ru_maxrss; /* macOS returns bytes; Linux returns KB */

    if (json_out) {
        printf("{\n");
        printf("  \"mode\": \"%s\",\n", audit_mode ? "audit" : "production");
        printf("  \"n\": %d,\n", mixed_n ? -1 : seen_n);
        printf("  \"k\": %d,\n", (explicit_k >= 0) ? explicit_k : ((seen_n >= 0 && seen_n <= 17 && !mixed_n) ? (17 - seen_n) : -1));
        printf("  \"use_rattler_rule\": %s,\n", use_rattler ? "true" : "false");
        printf("  \"total_input\": %llu,\n", (unsigned long long)total_input);
        printf("  \"fail_simple_or_deg\": %llu,\n", (unsigned long long)fail_simple_or_deg);
        printf("  \"fail_face\": %llu,\n", (unsigned long long)fail_face);
        printf("  \"fail_euler\": %llu,\n", (unsigned long long)fail_euler);
        printf("  \"fail_3conn\": %llu,\n", (unsigned long long)fail_3conn);
        printf("  \"inc_sum_anomalies\": %llu,\n", (unsigned long long)inc_sum_anomalies);
        printf("  \"funnel\": {\n");
        printf("    \"reject_early_a1\": %llu,\n", (unsigned long long)reject_early_a1);
        printf("    \"reject_early_a3\": %llu,\n", (unsigned long long)reject_early_a3);
        printf("    \"reject_early_rattler\": %llu,\n", (unsigned long long)reject_early_rattler);
        printf("    \"reject_early_a4\": %llu,\n", (unsigned long long)reject_early_a4);
        printf("    \"checked_3conn\": %llu\n", (unsigned long long)checked_3conn);
        printf("  },\n");
        printf("  \"filter_cpu_sec\": %.6f,\n", cpu_sec);
        printf("  \"peak_rss_raw\": %ld,\n", peak_rss_bytes);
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
    } else if (!emit_path || strcmp(emit_path, "-") != 0) {
        printf("mode=%s total_input=%llu filter_cpu_sec=%.6f checked_3conn=%llu inc_sum_anomalies=%llu\n",
               audit_mode ? "audit" : "production",
               (unsigned long long)total_input, cpu_sec,
               (unsigned long long)checked_3conn,
               (unsigned long long)inc_sum_anomalies);
        if (mode_max_face == 0 || mode_max_face == 6) {
            printf("[max_face=6] pass_all=%llu c1a_anom=%llu a1_impl_anom=%llu\n",
                   (unsigned long long)st6.pass_all,
                   (unsigned long long)st6.c1a_anomalies,
                   (unsigned long long)st6.a1_implication_anomalies);
        }
        if (mode_max_face == 0 || mode_max_face == 7) {
            printf("[max_face=7] pass_all=%llu c1a_anom=%llu a1_impl_anom=%llu\n",
                   (unsigned long long)st7.pass_all,
                   (unsigned long long)st7.c1a_anomalies,
                   (unsigned long long)st7.a1_implication_anomalies);
        }
    }

    if (inc_sum_anomalies > 0 || st6.c1a_anomalies > 0 || st7.c1a_anomalies > 0 ||
        st6.a1_implication_anomalies > 0 || st7.a1_implication_anomalies > 0) {
        fprintf(stderr, "ERROR: invariant anomaly detected!\n");
        return 3;
    }
    return 0;
}
