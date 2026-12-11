/* Output-only max-degree <= 5 plugin for plantri 5.8 (`-p` polytope mode).
 *
 * Completeness assumption:
 * - Hooks ONLY `#define FILTER` inside `got_one()` at output time.
 * - Does NOT hook `PRE_FILTER_POLY` or alter the generation search tree.
 * - Therefore, `plantri_md5 -p -f7 n` emits the exact subset of `plantri -p -f7 n`
 *   having `degree[i] <= 5` for all vertices `0 <= i < nv`.
 */

#define FILTER md5_output_filter

static int
md5_output_filter(int nbtot, int nbop, int doflip)
{
    (void)nbtot;
    (void)nbop;
    (void)doflip;
    for (int i = 0; i < nv; ++i) {
        if (degree[i] > 5) return FALSE;
    }
    return TRUE;
}
