/* Output-time M6 pruning plugin for plantri 5.8 (`-p` polytope mode).
 *
 * Scope & Soundness Boundary (Track B — Output-Time Filtering Only):
 * - Hooks ONLY `#define FILTER` inside `got_one()` at output time.
 * - Does NOT hook `PRE_FILTER_POLY`, `FAST_FILTER_POLY`, or `POLYSCAN_FILTER`,
 *   and does NOT alter the generation search tree in any way.
 * - Applies ONLY Lean-proved M5/M6 necessary conditions:
 *     1. Max degree <= 5 (M5: `degree[v] <= 5` for all v)
 *     2. A1(ii): deg-3 vertex has at most 1 incident 3-face (`admissible_deg3_at_most_one_triangle`)
 *     3. A3: no adjacent deg-5 vertices on a 4-face (`no_adjacent_deg5_in_rhombus`)
 *     4. A4: no tri/quad-only vertex with inc3 + 2*inc4 <= 5 (`no_tri_quad_only_vertex_of_weight_le_five`)
 *     5. M5 rattler face rule: if nv < M6_TARGET_N (default 17, so k = 17 - nv > 0),
 *        require at least one face of size >= 6 (`RattlerFaces` / M5 completeness).
 *        (Disable at compile time with `-DM6_NO_RATTLER` when testing without rattler rule.)
 *     6. A1(i): deg-3 vertex has at most 1 edge among its 3 neighbors (`admissible_deg3_neighbor_at_most_one_edge`)
 * - All surviving outputs MUST still be verified by the independent external verifier
 *   (`independent_class_filter_m6_fast` or `independent_class_filter_m6`).
 */

#ifndef M6_TARGET_N
#define M6_TARGET_N 17
#endif

#define FILTER m6_output_filter

static int
m6_are_adj(int u, int w)
{
    EDGE *e = firstedge[u];
    EDGE *ex = e;
    do {
        if (e->end == w) return TRUE;
        e = e->next;
    } while (e != ex);
    return FALSE;
}

static int
m6_output_filter(int nbtot, int nbop, int doflip)
{
    int i;
    int has_big_face = 0;
    int deg3_verts[MAXN];
    int n_deg3 = 0;

    (void)nbtot;
    (void)nbop;
    (void)doflip;

    /* Pass 1: fast max-degree <= 5 check (same fast-fail as plantri_md5). */
    for (i = 0; i < nv; ++i) {
        if (degree[i] > 5) return FALSE;
    }

    /* Pass 2: single pass over all directed edges using plantri's maintained `left_facesize`.
     * Around vertex i, the `degree[i]` outgoing edges' `left_facesize` values enumerate
     * the exact multiset of face sizes incident to i.
     * Every 4-face boundary edge appears in the direction having the 4-face on its left. */
    for (i = 0; i < nv; ++i) {
        int d = degree[i];
        int inc3 = 0, inc4 = 0;
        EDGE *e = firstedge[i];
        EDGE *ex = e;
        if (d == 5) {
            do {
                int lf = e->left_facesize;
                if (lf == 3) {
                    ++inc3;
                } else if (lf == 4) {
                    if (degree[e->end] == 5) return FALSE; /* A3 */
                    ++inc4;
                } else if (lf >= 6) {
                    has_big_face = 1;
                }
                e = e->next;
            } while (e != ex);
            /* For d == 5, inc3 + 2*inc4 <= 5 iff inc3 == 5, inc4 == 0 (all 5 faces are triangles). */
            if (inc3 == 5) return FALSE; /* A4 */
        } else if (d == 4) {
            do {
                int lf = e->left_facesize;
                if (lf == 3) {
                    ++inc3;
                } else if (lf == 4) {
                    ++inc4;
                } else if (lf >= 6) {
                    has_big_face = 1;
                }
                e = e->next;
            } while (e != ex);
            if (inc3 + inc4 == 4 && inc3 + 2 * inc4 <= 5) return FALSE; /* A4 */
        } else { /* d == 3 */
            do {
                int lf = e->left_facesize;
                if (lf == 3) {
                    ++inc3;
                } else if (lf == 4) {
                    ++inc4;
                } else if (lf >= 6) {
                    has_big_face = 1;
                }
                e = e->next;
            } while (e != ex);
            if (inc3 > 1) return FALSE; /* A1(ii) */
            if (inc3 + inc4 == 3 && inc3 + 2 * inc4 <= 5) return FALSE; /* A4 */
            deg3_verts[n_deg3++] = i;
        }
    }

#ifndef M6_NO_RATTLER
    if (nv < M6_TARGET_N && !has_big_face) return FALSE;
#endif

    /* Pass 3: A1(i) neighbor-edge check on deg-3 vertices (handles non-facial triangles too). */
    for (i = 0; i < n_deg3; ++i) {
        int v = deg3_verts[i];
        EDGE *e = firstedge[v];
        int a = e->end;
        int b = e->next->end;
        int c = e->next->next->end;
        int ne_cnt = m6_are_adj(a, b) + m6_are_adj(b, c) + m6_are_adj(a, c);
        if (ne_cnt > 1) return FALSE; /* A1(i) */
    }

    return TRUE;
}
