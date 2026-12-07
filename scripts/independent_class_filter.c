/* Independent planar_code filter checking class membership on raw `plantri -p` streams.
 *
 * Important scope distinction:
 * - This tool is an *independent class and invariant filter* over `plantri -p` output;
 *   it does NOT generate graphs independently and does NOT verify enumeration completeness
 *   of `plantri` itself.
 *
 * Reads `>>planar_code<<` (small n <= 255) on stdin, independently checks:
 *   1. simple undirected consistency and degrees in {3, 4, 5},
 *   2. vertex 3-connectivity (for all pairs u < v, G \ {u, v} is connected),
 *   3. face sizes in {3, 4, 5, 6} via rotation system face walk,
 *   4. Euler identity V - E + F = 2.
 * Prints total and class counts (plus triquad/pent/hex breakdown) on stdout.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 64

static int is_3conn(int n, const uint8_t deg[MAXN], const uint8_t nbr[MAXN][MAXN]) {
    if (n < 4) return 0;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            uint8_t vis[MAXN] = {0};
            int q[MAXN], qh = 0, qt = 0;
            int start = (u == 0) ? ((v == 1) ? 2 : 1) : 0;
            vis[u] = 1; vis[v] = 1; vis[start] = 1;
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

int main(void) {
    char hdr[15];
    if (fread(hdr, 1, 15, stdin) != 15 || memcmp(hdr, ">>planar_code<<", 15) != 0) {
        fprintf(stderr, "invalid planar_code header\n");
        return 2;
    }
    uint64_t total = 0, in_class = 0, cls_tq = 0, cls_pent = 0, cls_hex = 0;
    uint64_t fail_conn = 0;
    int ch;
    while ((ch = getchar()) != EOF) {
        int n = ch;
        if (n <= 0 || n >= MAXN) {
            fprintf(stderr, "unexpected n=%d\n", n);
            return 2;
        }
        uint8_t deg[MAXN] = {0};
        uint8_t nbr[MAXN][MAXN];
        int deg_ok = 1;
        int sum_deg = 0;
        for (int i = 0; i < n; ++i) {
            int d = 0, x;
            while ((x = getchar()) != EOF && x != 0) {
                if (d < MAXN) nbr[i][d] = (uint8_t)(x - 1);
                ++d;
            }
            if (x == EOF) {
                fprintf(stderr, "unexpected EOF\n");
                return 2;
            }
            deg[i] = (uint8_t)d;
            sum_deg += d;
            if (d < 3 || d > 5) deg_ok = 0;
        }
        ++total;
        if (!deg_ok || (sum_deg % 2) != 0) continue;
        int e = sum_deg / 2;

        /* Walk faces from rotation system */
        uint8_t used[MAXN][MAXN];
        for (int i = 0; i < n; ++i) memset(used[i], 0, deg[i]);
        int f = 0, max_f = 0, face_ok = 1;
        for (int u = 0; u < n && face_ok; ++u) {
            for (int idx = 0; idx < deg[u]; ++idx) {
                if (used[u][idx]) continue;
                int cur_u = u, cur_idx = idx, flen = 0;
                while (!used[cur_u][cur_idx]) {
                    used[cur_u][cur_idx] = 1;
                    int v = nbr[cur_u][cur_idx];
                    /* Find cur_u in nbr[v] */
                    int pos = -1;
                    for (int t = 0; t < deg[v]; ++t) {
                        if (nbr[v][t] == cur_u) { pos = t; break; }
                    }
                    if (pos < 0) { face_ok = 0; break; }
                    cur_idx = (pos == 0) ? (deg[v] - 1) : (pos - 1);
                    cur_u = v;
                    ++flen;
                    if (flen > 6) { face_ok = 0; break; }
                }
                if (!face_ok || flen < 3) { face_ok = 0; break; }
                if (flen > max_f) max_f = flen;
                ++f;
            }
        }
        if (!face_ok) continue;
        if (n - e + f != 2) continue;
        if (!is_3conn(n, deg, nbr)) { ++fail_conn; continue; }
        ++in_class;
        if (max_f <= 4) ++cls_tq;
        else if (max_f == 5) ++cls_pent;
        else ++cls_hex;
    }
    printf("total=%llu in_class=%llu fail_conn=%llu triquad=%llu pent=%llu hex=%llu\n",
           (unsigned long long)total, (unsigned long long)in_class, (unsigned long long)fail_conn,
           (unsigned long long)cls_tq, (unsigned long long)cls_pent, (unsigned long long)cls_hex);
    return 0;
}
