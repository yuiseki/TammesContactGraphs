/* Output-time M6 filter + proved-sound search-tree pruning plugin for plantri 5.8 (`-p`).
 *
 * Scope & Soundness Boundary (Track C — Sound Search-Tree Pruning):
 * - Output-time `FILTER`: identical to `scripts/plantri_m6_plugin.c` (M5 deg<=5 + rattler +
 *   Lean-proved M6 A1(i)/A1(ii)/A3/A4).
 * - Search-tree `PRE_FILTER_POLY` inside `scanpoly_c3` (which ONLY deletes edges from `oldfeas`,
 *   with `minpolydeg == 3`, monotone non-increasing degrees, monotone non-decreasing face sizes,
 *   and `newfeas` a subset of `oldfeas`):
 *     - Rule P2 (Excess-degree feasibility): Let U be the subset of `oldfeas` having one side
 *       `left_facesize == 3` and the other side `< maxfacesize`. Every edge deleted in any
 *       descendant must belong to U. Let `avail[v]` be the number of edges in U incident to v.
 *       Then every descendant G' satisfies `deg_{G'}(v) >= deg_G(v) - avail[v]`.
 *       If `deg_G(v) - avail[v] > 5` for any v, no descendant has max-degree <= 5 -> PRUNE.
 *     - Rule P4 (Tighter edge-budget bound): Every descendant G' satisfies
 *       `ne(G') >= ne(G) - 2*|U|`. If `ne(G) - 2*|U| > edgebound[1]` -> PRUNE.
 *     - Rule P3 (Permanently locked A1(ii) at degree-3 vertices): If `deg_G(v) == 3`, no edge
 *       incident to v can ever be deleted (`minpolydeg == 3`). An incident triangle (v, a, b)
 *       can only be enlarged by deleting its opposite edge opp=(a,b). If `deg_G(a) == 3`,
 *       `deg_G(b) == 3`, or the face across opp already has size `>= maxfacesize`, then opp can
 *       never be deleted in any descendant, so the triangle is permanently locked.
 *       If v has >= 2 permanently locked incident triangles, every descendant violates A1(ii)
 *       (`admissible_deg3_at_most_one_triangle`) -> PRUNE.
 * - Intended to be run with `-e:MAXE` where `MAXE = floor(5*n/2)` (Rule P1, built-in plantri
 *   upper edge bound from `2E <= 5n`).
 * - All surviving outputs MUST still be verified by the independent external verifier.
 */

#ifndef M6_TARGET_N
#define M6_TARGET_N 17
#endif

#define FILTER m6_output_filter
#define PRE_FILTER_POLY m6_pre_filter_poly(oldfeas, noldfeas)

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

    for (i = 0; i < nv; ++i) {
        if (degree[i] > 5) return FALSE;
    }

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

static int
m6_pre_filter_poly(EDGE *oldfeas[], int noldfeas)
{
    int i;
    int avail[MAXN];
    int n_usable = 0;

    for (i = 0; i < nv; ++i) avail[i] = 0;

    for (i = 0; i < noldfeas; ++i) {
        EDGE *e = oldfeas[i];
        int lf = e->left_facesize;
        int rf = e->invers->left_facesize;
        if ((lf == 3 && rf < maxfacesize) || (rf == 3 && lf < maxfacesize)) {
            ++n_usable;
            ++avail[e->start];
            ++avail[e->end];
        }
    }

    /* Rule P4: tighter edge-budget bound */
    if (ne - 2 * n_usable > edgebound[1]) return FALSE;

    /* Rule P2: per-vertex excess degree feasibility */
    for (i = 0; i < nv; ++i) {
        if (degree[i] > 5 && degree[i] - avail[i] > 5) return FALSE;
    }

    /* Rule P3: permanently locked A1(ii) at degree-3 vertices */
    for (i = 0; i < nv; ++i) {
        if (degree[i] == 3) {
            int locked_tri = 0;
            EDGE *e = firstedge[i];
            EDGE *ex = e;
            do {
                if (e->left_facesize == 3) {
                    /* Triangle on left of e=(i->b): e->prev=(i->a), e->prev->invers=(a->i),
                     * opp = e->prev->invers->prev = (a->b) with other face on left of opp. */
                    EDGE *opp = e->prev->invers->prev;
                    if (degree[opp->start] == 3 || degree[opp->end] == 3
                        || opp->left_facesize >= maxfacesize) {
                        ++locked_tri;
                        if (locked_tri >= 2) return FALSE;
                    }
                }
                e = e->next;
            } while (e != ex);
        }
    }

    return TRUE;
}
