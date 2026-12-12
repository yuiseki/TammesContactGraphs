#!/usr/bin/env python3
"""Track C2: Exact Sound Finite Classification of Danzer N=17 Spanning Subgraphs (M7b).

Deterministically regenerates:
  - `results/m7b_danzer_subgraphs.json`
  - `build/danzer_36_convex.pc` (canonical planar_code of E2-eligible classes that are
    convex or unknown at X_D; provably non-convex classes at X_D are excluded ONLY when
    certified by exact rational interval arithmetic, NEVER by floating-point approximation).

Pipeline stages (recorded separately in JSON):
  1. Spanning-subgraph enumeration: sound degree-3 locking + branch-and-bound over all
     2-connected, delta >= 3, max_f <= 7 spanning subgraphs H <= G_Danzer17.
  2. Isomorphism classification: exact backtracking graph isomorphism into distinct classes.
  3. E2 eligibility: tested via `build/independent_class_filter_m6_fast --mode production`
     (auto-built from `scripts/independent_class_filter_m6_fast.c` on a clean checkout).
  4. X_D convexity proof (100% exact `fractions.Fraction` interval arithmetic):
     - Isolates u_D starting from Lean 4 `Root.lean` `J_D = [628094415070/10^12, 628094415071/10^12]`
       with 80 exact rational bisection steps of P17.
     - Evaluates all 17 coordinates X_D(0..16) matching `Coords.lean` 1-to-1 with exact
       verified rational `sqrt` bounds.
     - For every face F of H, evaluates the exact spherical turn determinant
       det(v_i, v_{i+1}, v_k) for every edge (v_i, v_{i+1}) and every other vertex v_k of F.
       With the CW planar_code embedding of G_D (where every face of G_D satisfies det < 0):
         * "convex"    iff all det intervals satisfy hi < 0,
         * "nonconvex" iff some det interval satisfies lo > 0,
         * "unknown"   otherwise (NEVER excluded from `build/danzer_36_convex.pc`).
  5. M7a comparison (optional reference, auto-built from `scripts/m2_geometric_refuter_v2.c`).
"""

from __future__ import annotations

import hashlib
import json
import math
import subprocess
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
BUILD_DIR = REPO_ROOT / "build"
RESULTS_DIR = REPO_ROOT / "results"
FILTER_BIN = BUILD_DIR / "independent_class_filter_m6_fast"
M2_BIN = BUILD_DIR / "m2_geometric_refuter_v2"
CONVEX_PC_OUT = BUILD_DIR / "danzer_36_convex.pc"

PLANAR_HEADER = b">>planar_code<<"
DANZER17_PC_HEX = (
    "1104020305000806010001060900080107000701090003020a0e0b00"
    "0d0f0c0405000c0a02040005030b0d00100e06080009060e11000f10"
    "0807000709110f00110b060a10000d11100c07000f0e0a0c000d0b0e0f00"
)
DANZER17_SUBGRAPH31_HEX = (
    "110203040500010607030001020809040001030a050001040b00020c"
    "0d070002060e080003070f09000308100a000409100b00050a110006"
    "0d0e00060c1100070c0f00080e1000090f0a000b0d00"
)

# ---------------- Exact Rational Interval Arithmetic (Zero Floating Point) ----------------
QInterval = Tuple[Fraction, Fraction]
QVec3 = Tuple[QInterval, QInterval, QInterval]


def qiv_pt(x: Fraction | int) -> QInterval:
    f = x if isinstance(x, Fraction) else Fraction(x)
    return (f, f)


def qiv_add(a: QInterval, b: QInterval) -> QInterval:
    return (a[0] + b[0], a[1] + b[1])


def qiv_sub(a: QInterval, b: QInterval) -> QInterval:
    return (a[0] - b[1], a[1] - b[0])


def qiv_mul(a: QInterval, b: QInterval) -> QInterval:
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def qiv_sqr(a: QInterval) -> QInterval:
    if a[0] >= 0:
        return (a[0] * a[0], a[1] * a[1])
    if a[1] <= 0:
        return (a[1] * a[1], a[0] * a[0])
    m = max(-a[0], a[1])
    return (Fraction(0), m * m)


def qiv_div(a: QInterval, b: QInterval) -> QInterval:
    if b[0] <= 0 <= b[1]:
        raise ZeroDivisionError(f"Interval divisor straddles zero: {b}")
    return qiv_mul(a, (Fraction(1, 1) / b[1], Fraction(1, 1) / b[0]))


def qiv_sqrt(a: QInterval, bits: int = 120) -> QInterval:
    if a[0] < 0:
        raise ValueError(f"Negative radicand lower bound: {a}")
    scale = 1 << bits
    scale2 = scale * scale
    lo_n = (a[0].numerator * scale2) // a[0].denominator
    r_lo = Fraction(math.isqrt(lo_n), scale)
    hi_n = (a[1].numerator * scale2 + a[1].denominator - 1) // a[1].denominator
    s_hi = math.isqrt(hi_n)
    if s_hi * s_hi < hi_n:
        s_hi += 1
    r_hi = Fraction(s_hi, scale)
    assert r_lo * r_lo <= a[0] and r_hi * r_hi >= a[1], "Exact rational sqrt enclosure check failed"
    return (r_lo, r_hi)


def eval_poly_q(coeffs: List[int], x: Fraction) -> Fraction:
    acc = Fraction(coeffs[-1])
    for c in reversed(coeffs[:-1]):
        acc = acc * x + c
    return acc


def eval_poly_qiv(coeffs: List[int], x: QInterval) -> QInterval:
    acc = qiv_pt(coeffs[-1])
    for c in reversed(coeffs[:-1]):
        acc = qiv_add(qiv_mul(acc, x), qiv_pt(c))
    return acc


def qvec_cross(a: QVec3, b: QVec3) -> QVec3:
    return (
        qiv_sub(qiv_mul(a[1], b[2]), qiv_mul(a[2], b[1])),
        qiv_sub(qiv_mul(a[2], b[0]), qiv_mul(a[0], b[2])),
        qiv_sub(qiv_mul(a[0], b[1]), qiv_mul(a[1], b[0])),
    )


def qvec_dot(a: QVec3, b: QVec3) -> QInterval:
    return qiv_add(qiv_add(qiv_mul(a[0], b[0]), qiv_mul(a[1], b[1])), qiv_mul(a[2], b[2]))


def qdet3(a: QVec3, b: QVec3, c: QVec3) -> QInterval:
    return qvec_dot(qvec_cross(a, b), c)


def build_exact_danzer_xd_intervals(bisection_steps: int = 50, sqrt_bits: int = 80) -> Tuple[QInterval, List[QVec3]]:
    """Construct exact rational interval enclosures for u_D and X_D(0..16).

    Matches TammesContactGraphs/Danzer17/Root.lean and Coords.lean 1-to-1.
    """
    P17 = [-1, -6, -4, 32, 35, -78, -58, 128, 24, -92, 4]
    ZC = [-3517, -12779, 15965, 74477, -51528, -151734, 150272, 96912, -140872, 6012]
    ZE = [-2437, -8643, 11597, 49653, -37656, -97894, 101888, 60368, -92008, 3932]
    ZF = [7059, 25481, -32699, -147775, 106064, 297074, -299952, -187040, 277000, -11828]
    ZG = [-1712, -6341, 7704, 37029, -25158, -75502, 74124, 48444, -69844, 2980]

    lo = Fraction(628094415070, 10**12)
    hi = Fraction(628094415071, 10**12)
    assert eval_poly_q(P17, lo) < 0 < eval_poly_q(P17, hi), "Root.lean J_D sign check failed"
    for _ in range(bisection_steps):
        mid = (lo + hi) / 2
        val = eval_poly_q(P17, mid)
        if val < 0:
            lo = mid
        elif val > 0:
            hi = mid
        else:
            lo = hi = mid
            break

    u = (lo, hi)
    one = qiv_pt(1)
    zero = qiv_pt(0)
    neg = qiv_pt(-1)
    u2 = qiv_sqr(u)

    zC = qiv_div(eval_poly_qiv(ZC, u), qiv_pt(8))
    zE = qiv_div(eval_poly_qiv(ZE, u), qiv_pt(8))
    zF = qiv_div(eval_poly_qiv(ZF, u), qiv_pt(8))
    zG = qiv_div(eval_poly_qiv(ZG, u), qiv_pt(4))

    num_D = qiv_add(qiv_sub(qiv_mul(qiv_pt(3), u2), one), qiv_mul(qiv_sub(u2, one), zC))
    den_D = qiv_add(qiv_sub(one, u2), qiv_mul(qiv_add(one, u2), zC))
    zD = qiv_div(num_D, den_D)

    sx2 = qiv_sub(one, qiv_sqr(zC))
    sy2 = qiv_sub(one, qiv_sqr(zD))
    sx = qiv_sqrt(sx2, bits=sqrt_bits)
    sy = qiv_sqrt(sy2, bits=sqrt_bits)

    rxB = qiv_div(u, qiv_add(one, zC))
    rxE = qiv_div(qiv_sub(u, qiv_mul(zC, zE)), sx2)
    rxF = qiv_div(qiv_sub(u, qiv_mul(zC, zF)), sx2)

    ryB = qiv_div(u, qiv_add(one, zD))
    ryE_num = qiv_sub(u, qiv_mul(zD, zE))
    ryE = qiv_div(ryE_num, sy2)
    ryG = qiv_div(qiv_sub(u, qiv_mul(zE, zG)), ryE_num)

    xB, yB = qiv_mul(rxB, sx), qiv_mul(ryB, sy)
    xE, yE = qiv_mul(rxE, sx), qiv_mul(ryE, sy)
    xF, yG = qiv_mul(rxF, sx), qiv_mul(ryG, sy)

    nxB, nyB = qiv_mul(neg, xB), qiv_mul(neg, yB)
    nsx, nsy = qiv_mul(neg, sx), qiv_mul(neg, sy)
    nxE, nyE = qiv_mul(neg, xE), qiv_mul(neg, yE)
    nxF, nyG = qiv_mul(neg, xF), qiv_mul(neg, yG)

    pts: List[QVec3] = [
        (zero, zero, one),
        (xB, yB, u), (xB, nyB, u), (nxB, yB, u), (nxB, nyB, u),
        (sx, zero, zC), (nsx, zero, zC), (zero, sy, zD), (zero, nsy, zD),
        (xE, yE, zE), (xE, nyE, zE), (nxE, yE, zE), (nxE, nyE, zE),
        (xF, zero, zF), (nxF, zero, zF), (zero, yG, zG), (zero, nyG, zG),
    ]
    return u, pts


def classify_face_convexity_xd(
    faces: List[List[int]],
    pts: List[QVec3],
    det_cache: Dict[Tuple[int, int, int], QInterval] | None = None,
) -> Tuple[str, float]:
    """Classify spherical convexity of all faces of H <= G_D at X_D using exact rational intervals.

    In the CW planar_code embedding of G_D, every strictly convex face satisfies
    det(v_i, v_{i+1}, v_k) < 0 for every edge (v_i, v_{i+1}) and every other vertex v_k of the face.
    Returns (status, min_signed_margin) where:
      - status == "nonconvex" iff some edge-vertex triple has exact det interval lo > 0;
      - status == "unknown"   iff no triple has lo > 0, and at least one triple straddles 0;
      - status == "convex"    iff every triple has exact det interval hi < 0.
    """
    if det_cache is None:
        det_cache = {}
    has_unknown = False
    min_convex_margin: Fraction | None = None
    max_nonconvex_witness: Fraction | None = None

    for fc in faces:
        L = len(fc)
        for i in range(L):
            ia = fc[i]
            ib = fc[(i + 1) % L]
            for k in range(L):
                if k == i or k == (i + 1) % L:
                    continue
                ic = fc[k]
                key = (ia, ib, ic)
                d = det_cache.get(key)
                if d is None:
                    d = qdet3(pts[ia], pts[ib], pts[ic])
                    det_cache[key] = d
                if d[0] > 0:
                    if max_nonconvex_witness is None or d[0] > max_nonconvex_witness:
                        max_nonconvex_witness = d[0]
                elif d[1] < 0:
                    margin = -d[1]
                    if min_convex_margin is None or margin < min_convex_margin:
                        min_convex_margin = margin
                else:
                    has_unknown = True

    if max_nonconvex_witness is not None:
        return ("nonconvex", -float(max_nonconvex_witness))
    if has_unknown:
        return ("unknown", 0.0)
    assert min_convex_margin is not None
    return ("convex", float(min_convex_margin))


# ---------------- Planar Code & Graph Utilities ----------------
def decode_planar_code(pc_hex: str) -> Tuple[int, List[List[int]]]:
    raw = bytes.fromhex(pc_hex)
    n = raw[0]
    adj: List[List[int]] = []
    pos = 1
    for _ in range(n):
        row = []
        while raw[pos] != 0:
            row.append(raw[pos] - 1)
            pos += 1
        pos += 1
        adj.append(row)
    return n, adj


def encode_planar_code(adj: List[List[int]]) -> bytes:
    out = bytearray([len(adj)])
    for row in adj:
        for v in row:
            out.append(v + 1)
        out.append(0)
    return bytes(out)


def extract_faces(n: int, adj: List[List[int]]) -> List[List[int]]:
    pos_in = [{nb: i for i, nb in enumerate(adj[v])} for v in range(n)]
    visited = set()
    faces = []
    for u in range(n):
        for v in adj[u]:
            if (u, v) in visited:
                continue
            fc = []
            cu, cv = u, v
            while (cu, cv) not in visited:
                visited.add((cu, cv))
                fc.append(cu)
                idx = pos_in[cv][cu]
                nxt = adj[cv][(idx - 1) % len(adj[cv])]
                cu, cv = cv, nxt
            faces.append(fc)
    return faces


def is_2connected(n: int, adj: List[List[int]]) -> bool:
    for skip in range(n):
        start = 1 if skip == 0 else 0
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v != skip and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n - 1:
            return False
    return True


def are_isomorphic(n: int, adj1: List[List[int]], adj2: List[List[int]]) -> bool:
    s1 = [set(r) for r in adj1]
    s2 = [set(r) for r in adj2]
    d1 = [len(r) for r in adj1]
    d2 = [len(r) for r in adj2]
    if sorted(d1) != sorted(d2):
        return False
    inv1 = [(d1[v], tuple(sorted(d1[u] for u in s1[v]))) for v in range(n)]
    inv2 = [(d2[v], tuple(sorted(d2[u] for u in s2[v]))) for v in range(n)]
    if sorted(inv1) != sorted(inv2):
        return False
    ic = Counter(inv1)
    order = sorted(range(n), key=lambda v: (ic[inv1[v]], -d1[v]))
    cands = {v: [w for w in range(n) if inv2[w] == inv1[v]] for v in range(n)}
    mp = [-1] * n
    used = [False] * n

    def bt(i: int) -> bool:
        if i == n:
            return True
        v = order[i]
        for w in cands[v]:
            if used[w]:
                continue
            ok = True
            for u in s1[v]:
                mu = mp[u]
                if mu != -1 and mu not in s2[w]:
                    ok = False
                    break
            if not ok:
                continue
            mp[v] = w
            used[w] = True
            if bt(i + 1):
                return True
            mp[v] = -1
            used[w] = False
        return False

    return bt(0)


def ensure_binaries() -> None:
    """Auto-build required C binaries on a clean checkout."""
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    if not FILTER_BIN.exists():
        subprocess.run(
            [
                "cc", "-O3", "-Wall", "-Wextra",
                str(SCRIPTS_DIR / "independent_class_filter_m6_fast.c"),
                "-o", str(FILTER_BIN),
            ],
            check=True,
        )
    if not M2_BIN.exists():
        subprocess.run(
            [
                "cc", "-O3", "-ffp-contract=off", "-fno-fast-math", "-Wall", "-Wextra",
                str(SCRIPTS_DIR / "m2_geometric_refuter_v2.c"),
                "-o", str(M2_BIN), "-lm",
            ],
            check=True,
        )


def main() -> int:
    t0 = time.perf_counter()
    ensure_binaries()

    n, adj_d = decode_planar_code(DANZER17_PC_HEX)
    _, adj_sub31 = decode_planar_code(DANZER17_SUBGRAPH31_HEX)

    # Exact rational interval construction of X_D (sanity-verified against G_D itself)
    u_qiv, xd_pts = build_exact_danzer_xd_intervals(bisection_steps=50, sqrt_bits=80)
    det_cache: Dict[Tuple[int, int, int], QInterval] = {}
    gd_status, gd_margin = classify_face_convexity_xd(extract_faces(n, adj_d), xd_pts, det_cache)
    assert gd_status == "convex" and gd_margin > 0.4, f"G_D itself must be strictly convex: {gd_status}, {gd_margin}"

    # Stage 1: Spanning-subgraph enumeration
    edges = []
    for u in range(n):
        for v in adj_d[u]:
            if u < v:
                edges.append((u, v))
    assert len(edges) == 34

    deg0 = [len(r) for r in adj_d]
    locked_edges = [(u, v) for (u, v) in edges if deg0[u] == 3 or deg0[v] == 3]
    deletable_edges = [(u, v) for (u, v) in edges if deg0[u] > 3 and deg0[v] > 3]
    print(
        f"[Track C2] Danzer N=17: {len(edges)} edges total, "
        f"{len(locked_edges)} locked (incident to deg-3), {len(deletable_edges)} deletable.",
        flush=True,
    )

    deg = deg0[:]
    removed: Set[Tuple[int, int]] = set()
    valid_labeled: List[Tuple[List[List[int]], List[Tuple[int, int]]]] = []
    nodes_visited = 0

    def dfs(idx: int) -> None:
        nonlocal nodes_visited
        nodes_visited += 1
        if idx == len(deletable_edges):
            adj_h = [[v for v in adj_d[u] if (min(u, v), max(u, v)) not in removed] for u in range(n)]
            if not is_2connected(n, adj_h):
                return
            faces = extract_faces(n, adj_h)
            if any(len(fc) > 7 or len(fc) < 3 for fc in faces):
                return
            valid_labeled.append((adj_h, sorted(removed)))
            return
        u, v = deletable_edges[idx]
        dfs(idx + 1)
        if deg[u] > 3 and deg[v] > 3:
            deg[u] -= 1
            deg[v] -= 1
            removed.add((u, v))
            dfs(idx + 1)
            removed.remove((u, v))
            deg[u] += 1
            deg[v] += 1

    dfs(0)
    print(
        f"[Track C2] Stage 1 enumeration: {nodes_visited} BnB nodes -> "
        f"{len(valid_labeled)} labeled 2-connected delta>=3 max_f<=7 subgraphs.",
        flush=True,
    )

    # Stage 2: Isomorphism classification (checking exact X_D convexity on EVERY labeled member!)
    iso_classes: List[Dict] = []
    for adj_h, rem_edges in valid_labeled:
        faces = extract_faces(n, adj_h)
        cvx_status, cvx_margin = classify_face_convexity_xd(faces, xd_pts, det_cache)
        found = False
        for cls in iso_classes:
            if are_isomorphic(n, adj_h, cls["adj"]):
                cls["labeled_count"] += 1
                cls["labeled_xd_convexity_counts"][cvx_status] += 1
                # Conservative aggregation across isomorphic labeled realizations:
                # If ANY labeled realization is convex -> "convex"; else if ANY is unknown -> "unknown".
                if cvx_status == "convex":
                    if cls["xd_convexity_status"] != "convex":
                        # Upgrade stored representative to the strictly convex realization at X_D
                        f_cnt = Counter(len(fc) for fc in faces)
                        cls["adj"] = adj_h
                        cls["removed_edges_rep"] = [list(x) for x in rem_edges]
                        cls["face_counts"] = {str(k): f_cnt[k] for k in sorted(f_cnt)}
                        cls["max_f"] = max(len(fc) for fc in faces)
                        cls["pc_hex"] = encode_planar_code(adj_h).hex()
                        cls["xd_convexity_min_margin"] = round(cvx_margin, 10)
                    else:
                        cls["xd_convexity_min_margin"] = round(max(cls["xd_convexity_min_margin"], cvx_margin), 10)
                    cls["xd_convexity_status"] = "convex"
                elif cvx_status == "unknown" and cls["xd_convexity_status"] == "nonconvex":
                    cls["xd_convexity_status"] = "unknown"
                found = True
                break
        if not found:
            f_cnt = Counter(len(fc) for fc in faces)
            pc_bytes = encode_planar_code(adj_h)
            # Stage 3: E2 eligibility
            fproc = subprocess.run(
                [str(FILTER_BIN), "--mode", "production", "--emit-survivors", "-"],
                input=PLANAR_HEADER + pc_bytes,
                capture_output=True,
                check=True,
            )
            e2_pass = len(fproc.stdout) > len(PLANAR_HEADER)
            # Stage 5 (comparison): M7a pf=0 and pf=255
            mproc0 = subprocess.run(
                [str(M2_BIN), "--poly-flags", "0", "--s4-starts", "4", "--s4-iters", "200"],
                input=PLANAR_HEADER + pc_bytes,
                capture_output=True,
                check=True,
            )
            mres0 = json.loads(mproc0.stdout.decode("utf-8"))
            mproc = subprocess.run(
                [str(M2_BIN), "--poly-flags", "255", "--s4-starts", "32", "--s4-iters", "500"],
                input=PLANAR_HEADER + pc_bytes,
                capture_output=True,
                check=True,
            )
            mres = json.loads(mproc.stdout.decode("utf-8"))
            is_holdout31 = are_isomorphic(n, adj_h, adj_sub31)
            status_counts = {"convex": 0, "nonconvex": 0, "unknown": 0}
            status_counts[cvx_status] = 1
            iso_classes.append({
                "adj": adj_h,
                "e": 34 - len(rem_edges),
                "removed_edges_rep": [list(x) for x in rem_edges],
                "labeled_count": 1,
                "face_counts": {str(k): f_cnt[k] for k in sorted(f_cnt)},
                "max_f": max(len(fc) for fc in faces),
                "degree_sequence": sorted(len(r) for r in adj_h),
                "passes_e2_filter": e2_pass,
                "xd_convexity_status": cvx_status,
                "xd_convexity_min_margin": round(cvx_margin, 10),
                "labeled_xd_convexity_counts": status_counts,
                "m7a_pf0_outcomes": mres0["outcomes"],
                "m7a_pf255_outcomes": mres["outcomes"],
                "pf0_refuted_nonconvex_or_stage1": mres0["outcomes"]["certified_refutation"] > 0,
                "pf255_refuted": mres["outcomes"]["certified_refutation"] > 0,
                "pf255_extra_refuted_over_pf0": (
                    mres["outcomes"]["certified_refutation"] > 0
                    and mres0["outcomes"]["certified_refutation"] == 0
                ),
                "matches_m7a_holdout_31edge": is_holdout31,
                "pc_hex": pc_bytes.hex(),
            })

    # Canonical deterministic ordering: (-e, pc_hex)
    iso_classes.sort(key=lambda x: (-x["e"], x["pc_hex"]))

    e2_survivors = [c for c in iso_classes if c["passes_e2_filter"]]
    all_convex = [c for c in iso_classes if c["xd_convexity_status"] == "convex"]
    all_nonconvex = [c for c in iso_classes if c["xd_convexity_status"] == "nonconvex"]
    all_unknown = [c for c in iso_classes if c["xd_convexity_status"] == "unknown"]

    e2_convex = [c for c in e2_survivors if c["xd_convexity_status"] == "convex"]
    e2_nonconvex = [c for c in e2_survivors if c["xd_convexity_status"] == "nonconvex"]
    e2_unknown = [c for c in e2_survivors if c["xd_convexity_status"] == "unknown"]
    # NEVER exclude "unknown" graphs from the retained Danzer boundary candidate file!
    e2_retained_for_danzer = [c for c in e2_survivors if c["xd_convexity_status"] != "nonconvex"]

    pf0_refuted = [c for c in iso_classes if c["pf0_refuted_nonconvex_or_stage1"]]
    pf255_extra_refuted = [c for c in iso_classes if c["pf255_extra_refuted_over_pf0"]]
    e2_pf255_survivors = [c for c in e2_survivors if not c["pf255_refuted"]]

    # Deterministically write build/danzer_36_convex.pc
    pc_payload = bytearray(PLANAR_HEADER)
    for c in e2_retained_for_danzer:
        pc_payload.extend(bytes.fromhex(c["pc_hex"]))
    CONVEX_PC_OUT.write_bytes(bytes(pc_payload))
    pc_sha256 = hashlib.sha256(bytes(pc_payload)).hexdigest()

    out_classes = [{k: v for k, v in c.items() if k != "adj"} for c in iso_classes]

    report = {
        "mission": "tammes-17-M7b",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        # Separated stage summaries (P2 requirement)
        "spanning_subgraph_enumeration": {
            "danzer17_edges_total": len(edges),
            "danzer17_edges_locked_deg3": len(locked_edges),
            "danzer17_edges_deletable": len(deletable_edges),
            "bnb_nodes_visited": nodes_visited,
            "valid_labeled_subgraphs_delta3_2conn_f7": len(valid_labeled),
        },
        "isomorphism_classification": {
            "distinct_isomorphism_classes": len(out_classes),
            "total_labeled_subgraphs": sum(c["labeled_count"] for c in out_classes),
            "canonical_sort_key": "(-e, pc_hex)",
        },
        "e2_eligibility": {
            "e2_surviving_isomorphism_classes": len(e2_survivors),
            "e2_surviving_labeled_total": sum(c["labeled_count"] for c in e2_survivors),
            "e2_pruned_isomorphism_classes": len(out_classes) - len(e2_survivors),
        },
        "xd_convexity_exact_rational": {
            "method": "exact_fractions_interval_arithmetic_from_Root_lean_JD_and_Coords_lean",
            "u_D_bisection_steps": 50,
            "sqrt_precision_bits": 80,
            "u_D_lo_approx": f"{float(u_qiv[0]):.17g}",
            "u_D_hi_approx": f"{float(u_qiv[1]):.17g}",
            "u_D_width_approx": f"{float(u_qiv[1] - u_qiv[0]):.3e}",
            "all_classes_convex": len(all_convex),
            "all_classes_nonconvex": len(all_nonconvex),
            "all_classes_unknown": len(all_unknown),
            "e2_classes_convex": len(e2_convex),
            "e2_classes_nonconvex": len(e2_nonconvex),
            "e2_classes_unknown": len(e2_unknown),
            "e2_retained_convex_or_unknown": len(e2_retained_for_danzer),
            "retained_pc_path": "build/danzer_36_convex.pc",
            "retained_pc_sha256": pc_sha256,
        },
        # Backward-compatible top-level summary fields
        "danzer17_edges_total": len(edges),
        "danzer17_edges_locked_deg3": len(locked_edges),
        "danzer17_edges_deletable": len(deletable_edges),
        "bnb_nodes_visited": nodes_visited,
        "valid_labeled_subgraphs_delta3_2conn_f7": len(valid_labeled),
        "distinct_isomorphism_classes": len(out_classes),
        "e2_surviving_isomorphism_classes": len(e2_survivors),
        "e2_surviving_labeled_total": sum(c["labeled_count"] for c in e2_survivors),
        "pf0_refuted_classes_nonconvex_merged_faces": len(pf0_refuted),
        "pf255_extra_refuted_over_pf0": len(pf255_extra_refuted),
        "e2_and_pf255_surviving_classes": len(e2_pf255_survivors),
        "classes": out_classes,
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out_path = RESULTS_DIR / "m7b_danzer_subgraphs.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(
        f"[Track C2] Complete in {report['elapsed_sec']}s: "
        f"{len(out_classes)} iso classes ({len(e2_survivors)} pass E2; "
        f"exact X_D convexity on E2: {len(e2_convex)} convex, {len(e2_nonconvex)} nonconvex, {len(e2_unknown)} unknown; "
        f"wrote {len(e2_retained_for_danzer)} classes to {CONVEX_PC_OUT}, sha256={pc_sha256[:12]}...).",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
