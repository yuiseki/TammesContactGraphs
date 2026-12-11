# M6d Track C — Sound Search-Tree Pruning Analysis for `plantri 5.8` (`-p`)

## 1. Objective and Soundness Standard

Track C evaluates whether Lean-proved M5/M6 necessary conditions can prune the **internal search tree** of `plantri 5.8` under `-p` (3-connected planar polytope generation), reducing `gen_cpu` without risking any loss of completeness.

Every candidate search-tree pruning rule is held to a strict 5-point soundness criterion:
1. **Hook point** in `vendor_upstream/plantri/plantri58/plantri.c`.
2. **State monotonicity invariant** along every descendant path from the current search node $G$ to any emitted descendant $G'$.
3. **Formal proof of soundness**: why pruning $G$ can never eliminate any graph $G'$ satisfying the proved M5 + M6 predicates (`AdmissibleL17Pruned`).
4. **Canonical-path preservation**: confirmation that `plantri`'s canonical deletion order (`canon_edge_oriented`) is unaffected because pruning discards an entire canonical subtree rather than altering parent–child canonicality.
5. **Empirical parity & net-speedup audit**: exact graph-by-graph canonical survivor-set equality on $n = 8\dots 13$ and net CPU time vs `E2` (output-time `FILTER`).

---

## 2. Architecture of `plantri 5.8` Polytope Generation (`-p`)

In `vendor_upstream/plantri/plantri58/plantri.c`, `-p -fF n` executes two nested search trees:

1. **Outer triangulation tree (`scansimple`)**:
   - Builds all 3-connected simple planar triangulations on $n$ vertices starting from $K_4$ via `extend3`, `extend4`, and `extend5`.
   - At `nv == maxnv`, invokes `startpolyscan(nbtot, nbop)`.
   - **Cost share**: Generating all triangulations alone (`plantri -u 13`) takes `0.01 s` on Apple M4 Max, vs `28.50 s` for `plantri_m6 -p -f7 13`. Over **99.9%** of generator CPU is spent inside `scanpoly_c3`, not `scansimple`.

2. **Inner edge-deletion tree (`startpolyscan` $\to$ `scanpoly_c3`)**:
   - `startpolyscan` initializes `left_facesize = 3` on every directed edge and builds the initial `feasible` edge list of edges whose endpoints both have `degree > minpolydeg` (with `minpolydeg = 3`).
   - `scanpoly_c3(nbtot, nbop, oldfeas, noldfeas, oldmaxface, oldmaxlist0, oldmaxlist1)` (`plantri.c:6731–6820`) recursively deletes edges one at a time:
     ```c
     if (ne <= edgebound[1]) got_one(nbtot, nbop, 3);
     if (ne == edgebound[0]) return;
     if (ne - 2*noldfeas > edgebound[1]) return;
     #ifdef PRE_FILTER_POLY
     if (!(PRE_FILTER_POLY)) return;
     #endif
     ```
   - **Key structural invariants of `scanpoly_c3`**:
     - **Edge-deletion monotonicity**: Descendants $G'$ are strictly edge-deleted subgraphs of $G$ on the same vertex set ($E(G') \subseteq E(G)$).
     - **Feasible-list monotonicity**: `newfeas` is always a subset of `oldfeas` produced by `prune_poly_edgelist` (requiring both endpoints to have `degree > 3` and at least one incident face of size `3`). No edge outside `oldfeas` can ever be deleted in a descendant.
     - **Degree monotonicity**: $\deg_{G'}(v) \le \deg_G(v)$ and $\deg_{G'}(v) \ge 3$ for all $v$. Once $\deg_G(v) = 3$, no edge incident to $v$ can ever be deleted.
     - **Face-size monotonicity**: Every deletion merges a 3-face with an adjacent face of size $r \in [\text{oldmaxface}-1, \text{maxfacesize}-1]$ into a face of size $r + 1$. Thus `oldmaxface` is monotonically non-decreasing, and face sizes around any retained edge are monotonically non-decreasing.

---

## 3. Proved-Sound Pruning Rules (Implemented in `E3` / Ablations)

### Rule P1 — Built-in Edge Upper Bound (`-e:MAXE`, `MAXE = floor(5*n/2)`)
- **Mathematical basis**: Every M5-admissible graph has $\Delta(G) \le 5$, hence $2E = \sum_v \deg(v) \le 5n \implies E \le \lfloor 5n/2 \rfloor$.
- **Hook**: Built-in `plantri` switch `-e:MAXE` sets `edgebound[1] = 2 * MAXE`. Inside `scanpoly_c3`, `got_one` is skipped whenever `ne > edgebound[1]`, and the subtree is pruned whenever `ne - 2*noldfeas > edgebound[1]`.
- **Soundness**: Exact; edge count decreases by 1 per deletion and at most `noldfeas` edges can be deleted in the subtree.
- **Note**: Required minimum deletions from a triangulation ($3n - 6$ edges) is $(3n - 6) - \lfloor 5n/2 \rfloor = \lceil n/2 \rceil - 6$ (0 at $n=12$, 1 at $n=13, 14$, 2 at $n=15, 16$, 3 at $n=17$).

### Rule P2 — Per-Vertex Excess Degree Feasibility (`PRE_FILTER_POLY`)
- **Mathematical basis**: Every edge $e \in \text{oldfeas}$ that can be deleted in a descendant must satisfy $(e.\text{left} = 3 \land e.\text{right} < F_{\max}) \lor (e.\text{right} = 3 \land e.\text{left} < F_{\max})$. Let $U \subseteq \text{oldfeas}$ be this usable subset and $\text{avail}[v]$ be the number of edges of $U$ incident to $v$.
- **Soundness**: Every descendant $G'$ satisfies $\deg_{G'}(v) \ge \deg_G(v) - \text{avail}[v]$. If $\deg_G(v) - \text{avail}[v] > 5$ for any $v$, no descendant has $\Delta(G') \le 5$; pruning is 100% sound.

### Rule P3 — Permanently Locked A1(ii) at Degree-3 Vertices (`PRE_FILTER_POLY`)
- **Mathematical basis**: Lean theorem `admissible_deg3_at_most_one_triangle` (M6 A1(ii)) proves that every degree-3 vertex has at most 1 incident 3-face.
- **Soundness**: If $\deg_G(v) = 3$, no edge incident to $v$ can ever be deleted (`minpolydeg = 3`). An incident triangle $(v, a, b)$ can only be enlarged in a descendant by deleting its opposite edge $\text{opp} = (a, b)$. If $\deg_G(a) = 3$, $\deg_G(b) = 3$, or the other face across $\text{opp}$ already has size $\ge F_{\max}$ (or more strongly, $\text{opp} \notin U$), then $\text{opp}$ can never be deleted, so the triangle is permanently locked. If $v$ has $\ge 2$ permanently locked incident triangles, every descendant violates A1(ii); pruning is 100% sound.

### Rule P4 — Tighter Edge Budget Using $U$ (`PRE_FILTER_POLY`)
- **Soundness**: Since only edges in $U$ can be deleted, $\text{ne}(G') \ge \text{ne}(G) - 2|U|$. If $\text{ne}(G) - 2|U| > \text{edgebound}[1]$, pruning is 100% sound.

### Rule P5 (Ablation) — `oldmaxface` Monotonicity & Global Deletion Capacity $C_{\text{omf}}$
- **Mathematical basis**: Inside `scanpoly_c3`, `oldmaxface` is monotonically non-decreasing. Once $\text{oldmaxface} \ge 5$, no `(3, 3)` edge can ever be deleted (`3 < oldmaxface - 1`). Therefore no new face of size $\ge \text{oldmaxface} - 1$ can ever be created; each existing face of size $s \in [\text{oldmaxface}-1, F_{\max}-1]$ can absorb at most $F_{\max} - s$ triangles.
- **Soundness**:
  - When $\text{oldmaxface} = F_{\max}$, only `{3, F_max - 1}` edges in `oldfeas` can ever be deleted.
  - When $5 \le \text{oldmaxface} < F_{\max}$, total future edge deletions in the entire subtree are bounded above by $C_{\text{omf}} = \sum_{s = \text{omf}-1}^{F_{\max}-1} f_s (F_{\max} - s)$. If $\max_v (\deg(v) - 5) > C_{\text{omf}}$ or $\sum_{\deg(v) > 5} (\deg(v) - 5) > 2 C_{\text{omf}}$, no descendant can achieve $\Delta \le 5$.

---

## 4. Candidate Pruning Rules Explicitly Rejected as Unsound

| Rejected Candidate | Why It Is Unsound Inside `scanpoly_c3` / `scansimple` |
|---|---|
| Pruning $\Delta(G) > 5$ in `scansimple` | Valid M6 polytopes are obtained by deleting edges from triangulations that have vertices of degree $\ge 6$ (e.g., Danzer $N=17$ has 11 4-faces; triangulating those 11 4-faces raises vertex degrees to $\ge 6$). |
| Naive A3 pruning in `PRE_FILTER_POLY` | Two adjacent degree-5 vertices on a 4-face in $G$ can become valid in $G'$ if either vertex loses an incident edge or if the 4-face grows to a 5-face. |
| Naive A4 pruning in `PRE_FILTER_POLY` | A tri/quad-only vertex of weight $\le 5$ in $G$ can gain a 5/6/7-face or lose an incident edge in $G'$. |
| Rattler check (`f6 + f7 >= 1`) in `PRE_FILTER_POLY` | 6-faces and 7-faces are created *later* in the deletion tree; intermediate nodes with `oldmaxface <= 5` have `f6 = f7 = 0` yet are ancestors of valid M6 graphs. |
| Dual generation (`-d`) with `-f5` | In the dual $G^*$, $\Delta(G) \le 5$ becomes max face size $\le 5$, but the dual vertex count is $F = E - n + 2 \in [17, 25]$ for $n=17$, which explodes far faster than primal $n=17$. |

---

## 5. Empirical Results: Soundness Confirmed, Net Speedup Negative

All rules P1–P4 (packaged in `scripts/plantri_m6_pruned_plugin.c` as pipeline `E3`) passed **100% exact graph-by-graph canonical survivor-set parity** against `E0`/`E1`/`E2` on $n = 8\dots 13$ (`f = 6, 7`) and exact survivor count parity on $n = 14$ (`f = 7`: `145,562` survivors, `0` anomalies).

However, **instrumentation on $n = 12$ and $n = 13$ reveals why sound `PRE_FILTER_POLY` rules fail to yield a net CPU speedup over `E2`**:

### Node Distribution of `scanpoly_c3` ($n = 12, f = 7$)

| `oldmaxface` | `scanpoly_c3` Calls | Share of Tree |
|---:|---:|---:|
| 3 (triangulations) | 7,595 | 0.12% |
| 4 | 2,385,030 | 37.41% |
| 5 | 3,135,381 | 49.18% |
| 6 | 748,584 | 11.74% |
| 7 | 99,095 | 1.55% |
| **Total** | **6,375,685** | **100.00%** |

### Pruning Rate vs Generator CPU ($n = 12, 13$, Apple M4 Max)

| Variant | $n=12, f=7$ Calls | Pruned Subtrees | Reduction | $n=12$ Gen CPU | $n=13, f=7$ Gen CPU | Relative to `E2` |
|---|---:|---:|---:|---:|---:|---:|
| `E2` (output `FILTER` only) | 6,375,705 | 0 | 0.00% | 1.92 s | 28.41 s | **1.00x (fastest)** |
| `E2_P1` (`E2` + `-e:MAXE`) | 6,375,705 | — | — | 1.90 s | 28.53 s | 1.00x |
| `V1` (P3 fast only) | 6,193,893 | 183,982 | 2.85% | 2.08 s | — | 0.92x |
| `V2` (P2 lazy only) | 6,355,285 | 20,895 | 0.32% | 2.17 s | — | 0.88x |
| `E3` (`P1 + P2 + P3 + P4`) | 6,182,291 | 189,364 | 3.03% | 2.46 s | 35.49 s | 0.80x |
| `P5` (`oldmaxface` $C_{\text{omf}}$) | 6,326,918 | 278,307 | 4.37% | 2.31 s | 36.06 s | 0.79x |

*(On $n = 14, f = 7$, full exact 20-shard comparison confirmed the same ratio: `E2` = `504.28 s` CPU vs `E3` = `647.91 s` CPU, i.e., `E3` is `0.78x` of `E2`.)*

---

## 6. Structural Conclusion for Track C

1. **86.6% of `scanpoly_c3` nodes reside at `oldmaxface <= 5`**, where high-degree vertices still have abundant deletable incident edges and degree-3 vertices rarely have permanently locked triangles.
2. Sound necessary conditions only prune **3%–6%** of `scanpoly_c3` nodes (mostly at `oldmaxface >= 6`, near the leaves), so per-node inspection overhead outweighs the saved recursion.
3. Consequently, **`E2` (`plantri_m6` output-time `FILTER` + `independent_class_filter_m6_fast`) is at the practical performance ceiling of `plantri 5.8 -p`**. Achieving an order-of-magnitude further speedup in candidate generation would require a fundamentally different generator architecture (e.g., constructing max-degree-5 planar polytopes directly without traversing unconstrained triangulations) or stronger global mathematical pruning theorems.
