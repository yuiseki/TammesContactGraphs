#!/usr/bin/env python3
"""Independent certificate verifier for M2 geometric refutations (Tammes N=17, M6e).

Independently decodes each `pc_hex` planar_code record and verifies the certified
refutation using outward-rounded IEEE-754 interval arithmetic (`math.ulp`) in pure
Python stdlib, without trusting any intermediate state from `m2_geometric_refuter.c`.
"""

import argparse
import json
import math
import sys
import time
from typing import Dict, List, Optional, Tuple

# Exact Lean-proved outer bounds (M3 Root.lean, M5 Attainment.lean, M6 B1)
LEAN_U_MIN_F6 = 0.6
LEAN_U_MIN_F7 = math.cos(2.0 * math.pi / 7.0)  # ~0.6234898018587335
LEAN_U_MAX_D = 628094415071.0 / 1e12           # 0.628094415071


# ---------------- Outward-Rounded Interval Arithmetic (Python stdlib) ----------------
def _down(x: float, ulps: int = 4) -> float:
    return x - ulps * math.ulp(max(abs(x), 1e-300))


def _up(x: float, ulps: int = 4) -> float:
    return x + ulps * math.ulp(max(abs(x), 1e-300))


def iv_add(a: Tuple[float, float], b: Tuple[float, float]) -> Tuple[float, float]:
    return (_down(a[0] + b[0]), _up(a[1] + b[1]))


def iv_sub(a: Tuple[float, float], b: Tuple[float, float]) -> Tuple[float, float]:
    return (_down(a[0] - b[1]), _up(a[1] - b[0]))


def iv_mul(a: Tuple[float, float], b: Tuple[float, float]) -> Tuple[float, float]:
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (_down(min(ps)), _up(max(ps)))


def iv_sqr(a: Tuple[float, float]) -> Tuple[float, float]:
    if a[0] >= 0.0:
        return (_down(a[0] * a[0]), _up(a[1] * a[1]))
    if a[1] <= 0.0:
        return (_down(a[1] * a[1]), _up(a[0] * a[0]))
    m = max(-a[0], a[1])
    return (0.0, _up(m * m))


def iv_div(a: Tuple[float, float], b: Tuple[float, float]) -> Optional[Tuple[float, float]]:
    if b[0] <= 0.0 <= b[1]:
        return None
    inv = (_down(1.0 / b[1]), _up(1.0 / b[0]))
    return iv_mul(a, inv)


def iv_sqrt(a: Tuple[float, float]) -> Optional[Tuple[float, float]]:
    if a[1] < 0.0:
        return None
    lo = 0.0 if a[0] <= 0.0 else max(0.0, _down(math.sqrt(a[0])))
    hi = _up(math.sqrt(a[1]))
    return (lo, hi)


def iv_acos(a: Tuple[float, float]) -> Optional[Tuple[float, float]]:
    if a[1] < -1.0 or a[0] > 1.0:
        return None
    clo = max(-1.0, a[0])
    chi = min(1.0, a[1])
    lo = max(0.0, _down(math.acos(chi), 8))
    hi = min(math.pi + 1e-12, _up(math.acos(clo), 8))
    return (lo, hi)


def iv_cos_0_pi(th: Tuple[float, float]) -> Tuple[float, float]:
    a = min(math.pi, max(0.0, th[0]))
    b = min(math.pi, max(0.0, th[1]))
    return (max(-1.0, _down(math.cos(b), 8)), min(1.0, _up(math.cos(a), 8)))


def iv_sin_0_pi(th: Tuple[float, float]) -> Tuple[float, float]:
    a = min(math.pi, max(0.0, th[0]))
    b = min(math.pi, max(0.0, th[1]))
    sa, sb = math.sin(a), math.sin(b)
    lo = max(0.0, _down(min(sa, sb), 8))
    hi = 1.0 if (a <= math.pi * 0.5 <= b) else min(1.0, _up(max(sa, sb), 8))
    return (lo, hi)


def iv_inter(a: Tuple[float, float], b: Tuple[float, float]) -> Tuple[float, float]:
    return (max(a[0], b[0]), min(a[1], b[1]))


def iv_empty(a: Tuple[float, float]) -> bool:
    return a[0] > a[1] or math.isnan(a[0]) or math.isnan(a[1])


def iv_alpha(u: Tuple[float, float]) -> Tuple[float, float]:
    ratio = iv_div(u, iv_add((1.0, 1.0), u))
    assert ratio is not None
    res = iv_acos(ratio)
    assert res is not None
    return res


def iv_theta_sq(u: Tuple[float, float]) -> Tuple[float, float]:
    ratio = iv_div(iv_sub(u, (1.0, 1.0)), iv_add((1.0, 1.0), u))
    assert ratio is not None
    res = iv_acos(ratio)
    assert res is not None
    return res


def iv_rhombus_partner(u: Tuple[float, float], th1: Tuple[float, float]) -> Optional[Tuple[float, float]]:
    u2 = iv_sqr(u)
    one_m_u2 = iv_sub((1.0, 1.0), u2)
    c1 = iv_add(u2, iv_mul(one_m_u2, iv_cos_0_pi(th1)))
    one_p_c2 = iv_div(iv_mul((4.0, 4.0), u2), iv_add((1.0, 1.0), c1))
    if one_p_c2 is None:
        return None
    c2 = iv_sub(one_p_c2, (1.0, 1.0))
    cth2 = iv_div(iv_sub(c2, u2), one_m_u2)
    if cth2 is None:
        return None
    return iv_acos(cth2)


# 3D interval vector operations
IVec3 = Tuple[Tuple[float, float], Tuple[float, float], Tuple[float, float]]


def ivec_add(a: IVec3, b: IVec3) -> IVec3:
    return (iv_add(a[0], b[0]), iv_add(a[1], b[1]), iv_add(a[2], b[2]))


def ivec_sub(a: IVec3, b: IVec3) -> IVec3:
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]), iv_sub(a[2], b[2]))


def ivec_scale(s: Tuple[float, float], a: IVec3) -> IVec3:
    return (iv_mul(s, a[0]), iv_mul(s, a[1]), iv_mul(s, a[2]))


def ivec_dot(a: IVec3, b: IVec3) -> Tuple[float, float]:
    return iv_add(iv_add(iv_mul(a[0], b[0]), iv_mul(a[1], b[1])), iv_mul(a[2], b[2]))


def ivec_cross(a: IVec3, b: IVec3) -> IVec3:
    return (
        iv_sub(iv_mul(a[1], b[2]), iv_mul(a[2], b[1])),
        iv_sub(iv_mul(a[2], b[0]), iv_mul(a[0], b[2])),
        iv_sub(iv_mul(a[0], b[1]), iv_mul(a[1], b[0])),
    )


def ivec_norm2(a: IVec3) -> Tuple[float, float]:
    return iv_add(iv_add(iv_sqr(a[0]), iv_sqr(a[1])), iv_sqr(a[2]))


# ---------------- Independent Planar Code Decoder ----------------
class DecodedGraph:
    def __init__(self, raw: bytes):
        if len(raw) < 2:
            raise ValueError("empty planar_code record")
        self.n = raw[0]
        if self.n < 4 or self.n > 31:
            raise ValueError(f"invalid n={self.n}")
        self.nbr: List[List[int]] = []
        self.adj_mask: List[int] = [0] * self.n
        pos = 1
        for i in range(self.n):
            row: List[int] = []
            mask = 0
            while pos < len(raw) and raw[pos] != 0:
                v = raw[pos] - 1
                if v < 0 or v >= self.n or v == i or (mask & (1 << v)):
                    raise ValueError("invalid neighbor in planar_code")
                mask |= (1 << v)
                row.append(v)
                pos += 1
            if pos >= len(raw) or raw[pos] != 0:
                raise ValueError("missing 0 terminator in planar_code")
            pos += 1
            if len(row) < 3 or len(row) > 5:
                raise ValueError(f"degree {len(row)} outside [3,5]")
            self.nbr.append(row)
            self.adj_mask[i] = mask
        if pos != len(raw):
            raise ValueError("trailing bytes in planar_code")

        self.e = sum(len(r) for r in self.nbr) // 2
        self.faces: List[List[int]] = []
        used = [[False] * len(r) for r in self.nbr]
        for u in range(self.n):
            for idx in range(len(self.nbr[u])):
                if used[u][idx]:
                    continue
                face: List[int] = []
                cu, cidx = u, idx
                while not used[cu][cidx]:
                    used[cu][cidx] = True
                    face.append(cu)
                    v = self.nbr[cu][cidx]
                    p = self.nbr[v].index(cu)
                    cidx = (p - 1) % len(self.nbr[v])
                    cu = v
                    if len(face) > 7:
                        raise ValueError("face length > 7")
                if cu != u or cidx != idx or len(face) < 3:
                    raise ValueError("invalid face cycle")
                self.faces.append(face)
        if self.n - self.e + len(self.faces) != 2:
            raise ValueError("Euler formula failed")

        self.max_f = max(len(f) for f in self.faces)
        self.f_cnt = {k: sum(1 for f in self.faces if len(f) == k) for k in range(3, 8)}

        # Assign angle variables identically to the mathematical model
        self.n_vars = 0
        self.face_var_idx: List[List[int]] = []
        self.v_inc_var: List[List[int]] = [[] for _ in range(self.n)]
        self.v_tri_count: List[int] = [0] * self.n
        for fid, face in enumerate(self.faces):
            L = len(face)
            if L == 3:
                vids = [-1, -1, -1]
            elif L == 4:
                v0, v1 = self.n_vars, self.n_vars + 1
                self.n_vars += 2
                vids = [v0, v1, v0, v1]
            else:
                vids = list(range(self.n_vars, self.n_vars + L))
                self.n_vars += L
            self.face_var_idx.append(vids)
            for t, v in enumerate(face):
                self.v_inc_var[v].append(vids[t])
                if L == 3:
                    self.v_tri_count[v] += 1


def check_u_enclosure(g: DecodedGraph, u_lo: float, u_hi: float) -> Tuple[bool, str]:
    req_lo = LEAN_U_MIN_F7 if g.f_cnt[7] > 0 else LEAN_U_MIN_F6
    if u_lo > req_lo:
        return False, f"u_lo {u_lo} > required Lean lower bound {req_lo}"
    if u_hi < LEAN_U_MAX_D:
        return False, f"u_hi {u_hi} < required Lean upper bound {LEAN_U_MAX_D}"
    return True, ""


# ---------------- Stage 1 Independent Farkas Verifier ----------------
def verify_s1_cert(g: DecodedGraph, u_iv: Tuple[float, float], y_pairs: List[List[float]]) -> Tuple[bool, str]:
    a_iv = iv_alpha(u_iv)
    tsq_iv = iv_theta_sq(u_iv)
    a_lo, a_hi = a_iv
    two_tsq_hi = 2.0 * tsq_iv[1] + 1e-13
    pi_hi = math.pi + 1e-13

    nvars = 1 + g.n_vars
    is_quad = [False] * nvars
    for fid, face in enumerate(g.faces):
        if len(face) == 4:
            is_quad[1 + g.face_var_idx[fid][0]] = True
            is_quad[1 + g.face_var_idx[fid][1]] = True

    lb = [a_lo] * nvars
    ub = [a_hi] + [(2.0 * a_hi + 1e-13) if is_quad[j] else pi_hi for j in range(1, nvars)]

    rows: List[Tuple[Dict[int, float], float]] = []
    # 1. Vertex sums == 2*pi
    for v in range(g.n):
        r: Dict[int, float] = {}
        if g.v_tri_count[v] > 0:
            r[0] = float(g.v_tri_count[v])
        for vi in g.v_inc_var[v]:
            if vi >= 0:
                r[1 + vi] = r.get(1 + vi, 0.0) + 1.0
        rows.append((r, 2.0 * math.pi + 1e-13))
        rows.append(({k: -val for k, val in r.items()}, -2.0 * math.pi + 1e-13))

    # 2. Variable-to-alpha couplings
    for j in range(1, nvars):
        rows.append(({0: 1.0, j: -1.0}, 0.0))
        if is_quad[j]:
            rows.append(({0: -2.0, j: 1.0}, 0.0))

    # 3. Face constraints
    for fid, face in enumerate(g.faces):
        L = len(face)
        if L == 4:
            j0 = 1 + g.face_var_idx[fid][0]
            j1 = 1 + g.face_var_idx[fid][1]
            rows.append(({0: 3.0, j0: -1.0, j1: -1.0}, 0.0))
            rows.append(({j0: 1.0, j1: 1.0}, two_tsq_hi))
        elif L >= 5:
            r = {}
            for t in range(L):
                idx = 1 + g.face_var_idx[fid][t]
                r[idx] = r.get(idx, 0.0) - 1.0
            rows.append((r, -((L - 2) * math.pi) + 1e-13))

    # Outward-rounded Neumaier-Shcherbina Farkas verification
    yb = (0.0, 0.0)
    r_vec = [(0.0, 0.0)] * nvars
    for pair in y_pairs:
        idx = int(pair[0])
        val = float(pair[1])
        if idx < 0 or idx >= len(rows):
            return False, f"y index {idx} out of range (nrows={len(rows)})"
        if val < 0.0 or math.isnan(val) or math.isinf(val):
            return False, f"invalid y value {val}"
        if val == 0.0:
            continue
        row_dict, rhs = rows[idx]
        yb = iv_add(yb, iv_mul((val, val), (rhs, rhs)))
        for j, aij in row_dict.items():
            r_vec[j] = iv_add(r_vec[j], iv_mul((val, val), (aij, aij)))

    lhs = (0.0, 0.0)
    for j in range(nvars):
        lhs = iv_add(lhs, iv_mul(r_vec[j], (lb[j], ub[j])))

    margin = lhs[0] - yb[1]
    if margin > 1e-12:
        return True, f"margin={margin:.3e}"
    return False, f"Farkas IA check failed: lhs.lo={lhs[0]} <= yb.hi={yb[1]} (margin={margin:.3e})"


# ---------------- Stage 2 Independent Interval Propagation Verifier ----------------
def init_angle_box(g: DecodedGraph, u_iv: Tuple[float, float]) -> List[Tuple[float, float]]:
    a_iv = iv_alpha(u_iv)
    two_a = (a_iv[0], 2.0 * a_iv[1] + 1e-13)
    gen = (a_iv[0], math.pi + 1e-13)
    box = [(0.0, 0.0)] * g.n_vars
    for fid, face in enumerate(g.faces):
        L = len(face)
        if L == 4:
            box[g.face_var_idx[fid][0]] = two_a
            box[g.face_var_idx[fid][1]] = two_a
        elif L >= 5:
            for t in range(L):
                box[g.face_var_idx[fid][t]] = gen
    return box


def propagate_angles(g: DecodedGraph, u_iv: Tuple[float, float], box: List[Tuple[float, float]]) -> bool:
    a_iv = iv_alpha(u_iv)
    two_pi = (_down(2.0 * math.pi), _up(2.0 * math.pi))
    for _ in range(48):
        changed = False
        # 1. Vertex sums
        for v in range(g.n):
            inc = g.v_inc_var[v]
            s = (0.0, 0.0)
            for vi in inc:
                s = iv_add(s, a_iv if vi < 0 else box[vi])
            if s[1] < two_pi[0] or s[0] > two_pi[1]:
                return False
            for k, vi in enumerate(inc):
                if vi < 0:
                    continue
                rest = (0.0, 0.0)
                for j, vj in enumerate(inc):
                    if j != k:
                        rest = iv_add(rest, a_iv if vj < 0 else box[vj])
                nv = iv_inter(box[vi], iv_sub(two_pi, rest))
                if iv_empty(nv):
                    return False
                if nv[0] > box[vi][0] + 1e-12 or nv[1] < box[vi][1] - 1e-12:
                    box[vi] = nv
                    changed = True

        # 2. Rhombus coupling
        for fid, face in enumerate(g.faces):
            if len(face) != 4:
                continue
            v0, v1 = g.face_var_idx[fid][0], g.face_var_idx[fid][1]
            p1 = iv_rhombus_partner(u_iv, box[v0])
            if p1 is None:
                return False
            nv1 = iv_inter(box[v1], p1)
            if iv_empty(nv1):
                return False
            if nv1[0] > box[v1][0] + 1e-12 or nv1[1] < box[v1][1] - 1e-12:
                box[v1] = nv1
                changed = True
            p0 = iv_rhombus_partner(u_iv, box[v1])
            if p0 is None:
                return False
            nv0 = iv_inter(box[v0], p0)
            if iv_empty(nv0):
                return False
            if nv0[0] > box[v0][0] + 1e-12 or nv0[1] < box[v0][1] - 1e-12:
                box[v0] = nv0
                changed = True

        # 3. Girard
        for fid, face in enumerate(g.faces):
            L = len(face)
            if L < 5:
                continue
            min_sum = (L - 2) * math.pi - 1e-13
            hi_sum = sum(box[g.face_var_idx[fid][t]][1] for t in range(L))
            if hi_sum < min_sum:
                return False
            for t in range(L):
                vi = g.face_var_idx[fid][t]
                req_lo = min_sum - (hi_sum - box[vi][1])
                if req_lo > box[vi][0] + 1e-12:
                    if req_lo > box[vi][1]:
                        return False
                    box[vi] = (req_lo, box[vi][1])
                    changed = True

        if not changed:
            break
    return True


def verify_s2_cert(g: DecodedGraph, u_iv: Tuple[float, float], u_splits: int) -> Tuple[bool, str]:
    n_sub = 1 << u_splits
    step = (u_iv[1] - u_iv[0]) / n_sub
    for s in range(n_sub):
        lo = u_iv[0] + s * step
        hi = u_iv[1] if s == n_sub - 1 else (u_iv[0] + (s + 1) * step)
        sub_u = (lo, hi)
        box = init_angle_box(g, sub_u)
        if propagate_angles(g, sub_u, box):
            return False, f"subinterval {s}/{n_sub} survived propagation"
    return True, f"all {n_sub} u-subintervals refuted"


# ---------------- Stage 3 Independent 3D IA B&B Verifier ----------------
def check_placed_3d(g: DecodedGraph, u_iv: Tuple[float, float], placed: int, pos: List[Optional[IVec3]]) -> bool:
    for i in range(g.n):
        if not ((placed >> i) & 1):
            continue
        pi = pos[i]
        assert pi is not None
        n2 = ivec_norm2(pi)
        if n2[1] < 1.0 - 1e-9 or n2[0] > 1.0 + 1e-9:
            return False
        for j in range(i + 1, g.n):
            if not ((placed >> j) & 1):
                continue
            pj = pos[j]
            assert pj is not None
            dot = ivec_dot(pi, pj)
            if (g.adj_mask[i] >> j) & 1:
                if dot[1] < u_iv[0] or dot[0] > u_iv[1]:
                    return False
            else:
                if dot[0] > u_iv[1]:
                    return False
    return True


def place_triangle_3d(u: Tuple[float, float], pa: IVec3, pb: IVec3) -> Optional[IVec3]:
    one_p_u = iv_add((1.0, 1.0), u)
    c1 = iv_div(u, one_p_u)
    sq = iv_sqrt(iv_add((1.0, 1.0), iv_mul((2.0, 2.0), u)))
    if c1 is None or sq is None:
        return None
    c2 = iv_div(sq, one_p_u)
    if c2 is None:
        return None
    return ivec_add(ivec_scale(c1, ivec_add(pa, pb)), ivec_scale(c2, ivec_cross(pb, pa)))


def place_rhombus_3d(pa: IVec3, pb: IVec3, pc: IVec3) -> Optional[IVec3]:
    n = ivec_cross(pa, pc)
    n2 = ivec_norm2(n)
    if n2[0] <= 1e-12:
        return None
    coef = iv_div(iv_mul((2.0, 2.0), ivec_dot(pb, n)), n2)
    if coef is None:
        return None
    return ivec_sub(pb, ivec_scale(coef, n))


def place_hinge_3d(u: Tuple[float, float], pa: IVec3, pb: IVec3, th: Tuple[float, float]) -> Optional[IVec3]:
    s = iv_sqrt(iv_sub((1.0, 1.0), iv_sqr(u)))
    if s is None or s[0] <= 1e-12:
        return None
    inv_s = iv_div((1.0, 1.0), s)
    if inv_s is None:
        return None
    e1 = ivec_scale(inv_s, ivec_sub(pb, ivec_scale(u, pa)))
    e2 = ivec_cross(pa, e1)
    tang = ivec_sub(ivec_scale(iv_cos_0_pi(th), e1), ivec_scale(iv_sin_0_pi(th), e2))
    return ivec_add(ivec_scale(u, pa), ivec_scale(s, tang))


def propagate_3d(g: DecodedGraph, u_iv: Tuple[float, float], placed: int, pos: List[Optional[IVec3]]) -> Tuple[bool, int]:
    if not check_placed_3d(g, u_iv, placed, pos):
        return False, placed
    prog = True
    while prog:
        prog = False
        for face in g.faces:
            L = len(face)
            if L == 3:
                for t in range(3):
                    a, b, c = face[t], face[(t + 1) % 3], face[(t + 2) % 3]
                    if ((placed >> a) & 1) and ((placed >> b) & 1) and not ((placed >> c) & 1):
                        pc = place_triangle_3d(u_iv, pos[a], pos[b])  # type: ignore
                        if pc is None:
                            return False, placed
                        pos[c] = pc
                        placed |= (1 << c)
                        if not check_placed_3d(g, u_iv, placed, pos):
                            return False, placed
                        prog = True
            elif L == 4:
                for t in range(4):
                    a, b, c, e = face[t], face[(t + 1) & 3], face[(t + 2) & 3], face[(t + 3) & 3]
                    if ((placed >> a) & 1) and ((placed >> b) & 1) and ((placed >> c) & 1) and not ((placed >> e) & 1):
                        pe = place_rhombus_3d(pos[a], pos[b], pos[c])  # type: ignore
                        if pe is not None:
                            pos[e] = pe
                            placed |= (1 << e)
                            if not check_placed_3d(g, u_iv, placed, pos):
                                return False, placed
                            prog = True
    return True, placed


def verify_s3_cert(g: DecodedGraph, u_root: Tuple[float, float], seed: List[int], max_nodes: int) -> Tuple[bool, str]:
    sa, sb = int(seed[0]), int(seed[1])
    if not ((g.adj_mask[sa] >> sb) & 1):
        return False, f"seed [{sa},{sb}] is not an edge"
    all_mask = (1 << g.n) - 1
    stack = [(u_root, init_angle_box(g, u_root), 0)]
    used = 0
    limit = max(max_nodes * 2, 256)
    while stack:
        if used >= limit:
            return False, f"exceeded verification node limit {limit}"
        u_iv, abox, depth = stack.pop()
        used += 1
        abox = list(abox)
        if not propagate_angles(g, u_iv, abox):
            continue
        s_u = iv_sqrt(iv_sub((1.0, 1.0), iv_sqr(u_iv)))
        if s_u is None:
            continue
        pos: List[Optional[IVec3]] = [None] * g.n
        pos[sa] = ((0.0, 0.0), (0.0, 0.0), (1.0, 1.0))
        pos[sb] = (s_u, (0.0, 0.0), u_iv)
        placed = (1 << sa) | (1 << sb)
        ok, placed = propagate_3d(g, u_iv, placed, pos)
        if not ok:
            continue

        refuted_here = False
        best_c = None
        while placed != all_mask:
            candidates = []
            for fid, face in enumerate(g.faces):
                L = len(face)
                if L < 4:
                    continue
                for t in range(L):
                    w = face[(t - 1) % L]
                    a = face[t]
                    b = face[(t + 1) % L]
                    if ((placed >> a) & 1) and ((placed >> b) & 1) and not ((placed >> w) & 1):
                        vi = g.face_var_idx[fid][t]
                        wid = abox[vi][1] - abox[vi][0]
                        score = wid + (0.0 if L == 4 else 2.0)
                        candidates.append((score, fid, t, vi, w, a, b, wid))
            if not candidates:
                best_c = None
                break
            # 1. Soundly probe all available hinges for immediate 3D contradiction
            for _, cfid, ct, cvi, cw, ca, cb, cwid in candidates:
                pw = place_hinge_3d(u_iv, pos[ca], pos[cb], abox[cvi])  # type: ignore
                if pw is not None:
                    probe_pos = list(pos)
                    probe_pos[cw] = pw
                    ok2, _ = propagate_3d(g, u_iv, placed | (1 << cw), probe_pos)
                    if not ok2:
                        refuted_here = True
                        break
            if refuted_here:
                break
            # 2. Choose best_c with 1e-9 tie-break tolerance in (fid, t) order
            best_c = candidates[0]
            for c in candidates[1:]:
                if c[0] < best_c[0] - 1e-9:
                    best_c = c
            if best_c[7] <= 0.15:
                pw = place_hinge_3d(u_iv, pos[best_c[5]], pos[best_c[6]], abox[best_c[3]])  # type: ignore
                if pw is not None:
                    pos[best_c[4]] = pw
                    ok2, placed = propagate_3d(g, u_iv, placed | (1 << best_c[4]), pos)
                    if not ok2:
                        refuted_here = True
                        break
                    continue
            # 3. Sound 1-step bisection probe on wide hinges: if BOTH halves contradict, prune!
            for _, cfid, ct, cvi, cw, ca, cb, cwid in candidates:
                if cwid <= 1e-4:
                    continue
                mid = 0.5 * (abox[cvi][0] + abox[cvi][1])
                pw_l = place_hinge_3d(u_iv, pos[ca], pos[cb], (abox[cvi][0], mid))  # type: ignore
                pw_r = place_hinge_3d(u_iv, pos[ca], pos[cb], (mid, abox[cvi][1]))  # type: ignore
                if pw_l is not None and pw_r is not None:
                    pl_pos = list(pos)
                    pl_pos[cw] = pw_l
                    ok_l, _ = propagate_3d(g, u_iv, placed | (1 << cw), pl_pos)
                    if not ok_l:
                        pr_pos = list(pos)
                        pr_pos[cw] = pw_r
                        ok_r, _ = propagate_3d(g, u_iv, placed | (1 << cw), pr_pos)
                        if not ok_r:
                            refuted_here = True
                            break
            break
        if refuted_here:
            continue

        if placed == all_mask:
            if u_iv[1] - u_iv[0] > 1e-4 and depth < 14:
                mid = 0.5 * (u_iv[0] + u_iv[1])
                stack.append(((u_iv[0], mid), abox, depth + 1))
                stack.append(((mid, u_iv[1]), abox, depth + 1))
                continue
            return False, "all vertices placed without contradiction"

        if best_c is None or depth >= 14:
            return False, "no branchable hinge remaining"

        best_var = best_c[3]

        var_w = abox[best_var][1] - abox[best_var][0]
        u_w = u_iv[1] - u_iv[0]
        if var_w > 1e-4 and var_w >= 4.0 * u_w:
            mid = 0.5 * (abox[best_var][0] + abox[best_var][1])
            b1, b2 = list(abox), list(abox)
            b1[best_var] = (abox[best_var][0], mid)
            b2[best_var] = (mid, abox[best_var][1])
            stack.append((u_iv, b1, depth + 1))
            stack.append((u_iv, b2, depth + 1))
        elif u_w > 1e-5:
            mid = 0.5 * (u_iv[0] + u_iv[1])
            stack.append(((u_iv[0], mid), abox, depth + 1))
            stack.append(((mid, u_iv[1]), abox, depth + 1))
        else:
            return False, "box collapsed without contradiction"

    return True, f"verified in {used} B&B nodes"


def verify_certificate_record(rec: dict) -> Tuple[bool, str, float]:
    t0 = time.perf_counter()
    try:
        raw = bytes.fromhex(rec["pc_hex"])
        g = DecodedGraph(raw)
        u_lo, u_hi = float(rec["u"][0]), float(rec["u"][1])
        ok_u, msg_u = check_u_enclosure(g, u_lo, u_hi)
        if not ok_u:
            return False, msg_u, (time.perf_counter() - t0) * 1e3

        stage = rec["stage"]
        if stage == "S1_angle_lp":
            ok, msg = verify_s1_cert(g, (u_lo, u_hi), rec["y"])
        elif stage == "S2_interval_prop":
            ok, msg = verify_s2_cert(g, (u_lo, u_hi), int(rec["u_splits"]))
        elif stage in ("S3_rigid_3d_ia", "S3_bnb_3d_ia"):
            ok, msg = verify_s3_cert(g, (u_lo, u_hi), rec["seed"], int(rec.get("nodes", 128)))
        else:
            ok, msg = False, f"unknown stage {stage}"
    except Exception as exc:
        ok, msg = False, f"exception: {exc}"
    dt_ms = (time.perf_counter() - t0) * 1e3
    return ok, msg, dt_ms


def verify_file(path: str, max_certs: int = 0) -> dict:
    total = 0
    passed = 0
    failed = 0
    failures: List[dict] = []
    by_stage: Dict[str, dict] = {}
    t_start = time.perf_counter()

    with open(path, "r", encoding="utf-8") as fp:
        for line in fp:
            line = line.strip()
            if not line:
                continue
            if max_certs > 0 and total >= max_certs:
                break
            rec = json.loads(line)
            stage = rec.get("stage", "unknown")
            st = by_stage.setdefault(stage, {"total": 0, "passed": 0, "failed": 0, "time_ms": 0.0})
            ok, msg, dt_ms = verify_certificate_record(rec)
            total += 1
            st["total"] += 1
            st["time_ms"] += dt_ms
            if ok:
                passed += 1
                st["passed"] += 1
            else:
                failed += 1
                st["failed"] += 1
                if len(failures) < 20:
                    failures.append({"idx": rec.get("idx"), "stage": stage, "reason": msg})

    wall_ms = (time.perf_counter() - t_start) * 1e3
    for st in by_stage.values():
        st["mean_ms"] = round(st["time_ms"] / st["total"], 4) if st["total"] else 0.0
        st["time_ms"] = round(st["time_ms"], 3)

    return {
        "total_checked": total,
        "passed": passed,
        "failed": failed,
        "pass_rate": round(passed / total, 6) if total else 1.0,
        "total_verify_ms": round(wall_ms, 3),
        "mean_ms_per_cert": round(wall_ms / total, 4) if total else 0.0,
        "by_stage": by_stage,
        "failures": failures,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Independently verify M2 refutation certificates.")
    ap.add_argument("certs_jsonl", help="Path to JSONL certificates emitted by m2_geometric_refuter")
    ap.add_argument("--max-certs", type=int, default=0, help="Limit number of certificates checked (0=all)")
    args = ap.parse_args()

    res = verify_file(args.certs_jsonl, max_certs=args.max_certs)
    print(json.dumps(res, indent=2))
    return 0 if res["failed"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
