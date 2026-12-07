#!/usr/bin/env python3
"""Independent M4 stress, left-inverse spectral, and Gram-bridge verifier & Lean emitter.

Usage:
  python3 scripts/verify_m4_certificates.py
  python3 scripts/verify_m4_certificates.py --emit-lean
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import math
from pathlib import Path
import numpy as np
import sympy as sp


ORBIT_SIZES = [4, 4, 4, 4, 4, 2, 4, 4, 4]
DANZER_EDGES: list[tuple[int, int]] = [
    (0, 1), (0, 2), (0, 3), (0, 4),
    (1, 5), (2, 5), (3, 6), (4, 6),
    (1, 7), (3, 7), (2, 8), (4, 8),
    (5, 9), (5, 10), (6, 11), (6, 12),
    (7, 9), (7, 11), (8, 10), (8, 12),
    (5, 13), (6, 14),
    (9, 13), (10, 13), (11, 14), (12, 14),
    (9, 15), (11, 15), (10, 16), (12, 16),
    (13, 15), (14, 15), (13, 16), (14, 16),
]

# Rational equilibrium stress candidate (denominator 10^7, summing to 1 exactly).
W_ORBIT_NUMS = [303832, 381807, 317939, 366758, 349843, 311024, 94243, 256880, 273186]
W_DENOM = 10_000_000
W_MIN = Fraction(94243, W_DENOM)

# Certified rational constants verified in Lean 4
ETA_CERT = Fraction(1, 500_000)       # 2e-6 > certified interval bound ~1.865e-6
C_CERT = Fraction(1, 12)              # < 0.08547 < sigma_min(A)
KAPPA_CERT = Fraction(1, 8000)        # <= (W_MIN * C_CERT / 6 - ETA_CERT) / (1 - W_MIN)
R_CERT = Fraction(1, 16000)           # min(1, KAPPA_CERT / 2)
DELTA_GRAM = Fraction(1, 2_000_000)   # 70 * DELTA_GRAM < R_CERT

SA = 10_000
SB = 1_000
DELTA_B = Fraction(21, 2)             # 10.5
DELTA_BA = Fraction(1, 20)            # 0.05
DELTA_A = Fraction(1, 200)            # 0.005


def check_stress_certificate(
    edges: list[tuple[int, int]],
    weights: list[Fraction],
    w_min: Fraction,
    c_bound: Fraction,
    eta_bound: Fraction,
) -> None:
    """Validate M4 equilibrium stress residual assumptions via exact rationals."""
    if not edges:
        raise ValueError("Edge set E must be non-empty")
    if not (Fraction(0) < w_min < Fraction(1)):
        raise ValueError(f"w_min must satisfy 0 < w_min < 1, got {w_min}")
    if len(weights) != len(edges):
        raise ValueError("Stress weights length mismatch with edge list")
    if any(w < w_min for w in weights):
        raise ValueError("Every stress weight must satisfy w >= w_min")
    if sum(weights, Fraction(0)) != Fraction(1):
        raise ValueError(f"Normalized stress weights must sum to 1, got {sum(weights, Fraction(0))}")
    if c_bound <= 0:
        raise ValueError(f"Spectral lower bound c must be positive, got {c_bound}")
    if eta_bound < 0:
        raise ValueError(f"Residual bound eta must be non-negative, got {eta_bound}")
    lhs = eta_bound * eta_bound * len(edges)
    rhs = (w_min * c_bound) * (w_min * c_bound)
    if lhs >= rhs:
        raise ValueError(
            f"Residual bound eta violates eta < w_min * c / sqrt(|E|): {eta_bound}^2 * {len(edges)} >= ({w_min} * {c_bound})^2"
        )


def check_left_inverse_spectral_certificate(
    a0_int: np.ndarray,
    b0_int: np.ndarray,
    sa: int,
    sb: int,
    delta_b: Fraction,
    delta_ba: Fraction,
    delta_a: Fraction,
) -> dict:
    """Validate exact integer Frobenius left-inverse condition without float SVD axioms."""
    if a0_int.ndim != 2 or b0_int.ndim != 2:
        raise ValueError("Matrices must be 2-dimensional")
    m, n = a0_int.shape
    if m == 0 or n == 0 or b0_int.shape != (n, m):
        raise ValueError(f"Incompatible shapes A0={a0_int.shape}, B0={b0_int.shape}")
    if sa <= 0 or sb <= 0:
        raise ValueError("Quantization scales must be positive")
    if delta_b <= 0 or delta_ba < 0 or delta_a < 0:
        raise ValueError("Invalid Frobenius norm bounds")

    b_frob_int_sq = 0
    for i in range(n):
        for r in range(m):
            v = int(b0_int[i, r])
            b_frob_int_sq += v * v
    if Fraction(b_frob_int_sq, sb * sb) > delta_b * delta_b:
        raise ValueError("||B0||_F^2 exceeds delta_b^2")

    cols = [[(r, int(a0_int[r, j])) for r in range(m) if int(a0_int[r, j]) != 0] for j in range(n)]
    scale_ba = sa * sb
    ba_err_int_sq = 0
    for i in range(n):
        row = b0_int[i]
        for j in range(n):
            dot = sum(int(row[r]) * v for r, v in cols[j])
            diff = (scale_ba if i == j else 0) - dot
            ba_err_int_sq += diff * diff
    if Fraction(ba_err_int_sq, scale_ba * scale_ba) > delta_ba * delta_ba:
        raise ValueError("||I - B0 * A0||_F^2 exceeds delta_ba^2")

    if delta_ba + delta_b * delta_a >= Fraction(1):
        raise ValueError(f"Perturbation margin violated: {delta_ba + delta_b * delta_a} >= 1")

    return {
        "b_frob_int_sq": b_frob_int_sq,
        "ba_err_int_sq": ba_err_int_sq,
        "c_true": (Fraction(1) - (delta_ba + delta_b * delta_a)) / delta_b,
    }


def exact_coords_float() -> tuple[float, np.ndarray, dict[str, float]]:
    u_sym = sp.Symbol("u")
    p17 = (
        4 * u_sym**10 - 92 * u_sym**9 + 24 * u_sym**8 + 128 * u_sym**7
        - 58 * u_sym**6 - 78 * u_sym**5 + 35 * u_sym**4 + 32 * u_sym**3
        - 4 * u_sym**2 - 6 * u_sym - 1
    )
    uD = float(sp.nsolve(p17, 0.6281))

    def eval_p(coeffs: list[int], d: int, x: float) -> float:
        return sum(c * (x**k) for k, c in enumerate(coeffs)) / d

    zC = eval_p([-3517, -12779, 15965, 74477, -51528, -151734, 150272, 96912, -140872, 6012], 8, uD)
    zE = eval_p([-2437, -8643, 11597, 49653, -37656, -97894, 101888, 60368, -92008, 3932], 8, uD)
    zF = eval_p([7059, 25481, -32699, -147775, 106064, 297074, -299952, -187040, 277000, -11828], 8, uD)
    zG = eval_p([-1712, -6341, 7704, 37029, -25158, -75502, 74124, 48444, -69844, 2980], 4, uD)
    zD = (3 * uD**2 - 1 + (uD**2 - 1) * zC) / (1 - uD**2 + (1 + uD**2) * zC)
    sx, sy = float(np.sqrt(1 - zC**2)), float(np.sqrt(1 - zD**2))
    rxB = uD / (1 + zC)
    rxE = (uD - zC * zE) / (1 - zC**2)
    rxF = (uD - zC * zF) / (1 - zC**2)
    ryB = uD / (1 + zD)
    ryE = (uD - zD * zE) / (1 - zD**2)
    ryG = (uD - zE * zG) / (uD - zD * zE)
    xB, yB = rxB * sx, ryB * sy
    xE, yE = rxE * sx, ryE * sy
    xF, yG = rxF * sx, ryG * sy

    scalars = {
        "one": 1.0,
        "uD": uD,
        "zC": zC,
        "zD": zD,
        "zE": zE,
        "zF": zF,
        "zG": zG,
        "sx": sx,
        "sy": sy,
        "xB": xB,
        "yB": yB,
        "xE": xE,
        "yE": yE,
        "xF": xF,
        "yG": yG,
    }
    verts = np.array(
        [
            [0.0, 0.0, 1.0],
            [xB, yB, uD],
            [xB, -yB, uD],
            [-xB, yB, uD],
            [-xB, -yB, uD],
            [sx, 0.0, zC],
            [-sx, 0.0, zC],
            [0.0, sy, zD],
            [0.0, -sy, zD],
            [xE, yE, zE],
            [xE, -yE, zE],
            [-xE, yE, zE],
            [-xE, -yE, zE],
            [xF, 0.0, zF],
            [-xF, 0.0, zF],
            [0.0, yG, zG],
            [0.0, -yG, zG],
        ],
        dtype=float,
    )
    return uD, verts, scalars


BASE_ORDER = [
    ("one", "1"),
    ("uD", "uD"),
    ("zC", "zC uD"),
    ("zD", "zD uD"),
    ("zE", "zE uD"),
    ("zF", "zF uD"),
    ("zG", "zG uD"),
    ("sx", "sx uD"),
    ("sy", "sy uD"),
    ("xB", "rxB uD * sx uD"),
    ("yB", "ryB uD * sy uD"),
    ("xE", "rxE uD * sx uD"),
    ("yE", "ryE uD * sy uD"),
    ("xF", "rxF uD * sx uD"),
    ("yG", "ryG uD * sy uD"),
]

BASE_SIGNS = {
    "one": +1,
    "uD": +1,
    "zC": +1,
    "zD": +1,
    "zE": -1,
    "zF": -1,
    "zG": -1,
    "sx": +1,
    "sy": +1,
    "xB": +1,
    "yB": +1,
    "xE": +1,
    "yE": +1,
    "xF": +1,
    "yG": +1,
}


def coords_lean_intervals() -> tuple[dict[str, tuple[Fraction, Fraction]], list[list[tuple[Fraction, Fraction]]]]:
    """Return exact outward Fraction intervals matching `Coords.lean`."""
    def imul(a, b):
        ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        return (min(ps), max(ps))

    def ineg(a):
        return (-a[1], -a[0])

    sx_lo, sx_hi = Fraction(999316, 10**6), Fraction(999318, 10**6)
    sy_lo, sy_hi = Fraction(969458, 10**6), Fraction(969461, 10**6)
    assert sx_lo**2 <= Fraction(998634, 10**6)
    assert Fraction(998635, 10**6) <= sx_hi**2
    assert sy_lo**2 <= Fraction(939850, 10**6)
    assert Fraction(939853, 10**6) <= sy_hi**2

    iv = {
        "one": (Fraction(1), Fraction(1)),
        "uD": (Fraction(6280944, 10**7), Fraction(6280945, 10**7)),
        "zC": (Fraction(36948, 10**6), Fraction(36949, 10**6)),
        "zD": (Fraction(245250, 10**6), Fraction(245253, 10**6)),
        "zE": (Fraction(-276782, 10**6), Fraction(-276781, 10**6)),
        "zF": (Fraction(-754399, 10**6), Fraction(-754398, 10**6)),
        "zG": (Fraction(-832577, 10**6), Fraction(-832576, 10**6)),
        "sx": (sx_lo, sx_hi),
        "sy": (sy_lo, sy_hi),
        "rxB": (Fraction(605713, 10**6), Fraction(605715, 10**6)),
        "rxE": (Fraction(639193, 10**6), Fraction(639195, 10**6)),
        "rxF": (Fraction(656864, 10**6), Fraction(656867, 10**6)),
        "ryB": (Fraction(504390, 10**6), Fraction(504393, 10**6)),
        "ryE": (Fraction(740514, 10**6), Fraction(740519, 10**6)),
        "ryG": (Fraction(571358, 10**6), Fraction(571362, 10**6)),
    }
    iv["xB"] = imul(iv["rxB"], iv["sx"])
    iv["yB"] = imul(iv["ryB"], iv["sy"])
    iv["xE"] = imul(iv["rxE"], iv["sx"])
    iv["yE"] = imul(iv["ryE"], iv["sy"])
    iv["xF"] = imul(iv["rxF"], iv["sx"])
    iv["yG"] = imul(iv["ryG"], iv["sy"])

    zero = (Fraction(0), Fraction(0))
    xiv = [
        [zero, zero, iv["one"]],
        [iv["xB"], iv["yB"], iv["uD"]],
        [iv["xB"], ineg(iv["yB"]), iv["uD"]],
        [ineg(iv["xB"]), iv["yB"], iv["uD"]],
        [ineg(iv["xB"]), ineg(iv["yB"]), iv["uD"]],
        [iv["sx"], zero, iv["zC"]],
        [ineg(iv["sx"]), zero, iv["zC"]],
        [zero, iv["sy"], iv["zD"]],
        [zero, ineg(iv["sy"]), iv["zD"]],
        [iv["xE"], iv["yE"], iv["zE"]],
        [iv["xE"], ineg(iv["yE"]), iv["zE"]],
        [ineg(iv["xE"]), iv["yE"], iv["zE"]],
        [ineg(iv["xE"]), ineg(iv["yE"]), iv["zE"]],
        [iv["xF"], zero, iv["zF"]],
        [ineg(iv["xF"]), zero, iv["zF"]],
        [zero, iv["yG"], iv["zG"]],
        [zero, ineg(iv["yG"]), iv["zG"]],
    ]
    return iv, xiv


def atom_table_and_matrix(scalars: dict[str, float]) -> tuple[list[int], np.ndarray, np.ndarray, np.ndarray]:
    """Build consistent 61-atom integer quantization table and (54 x 51) float/int matrices."""
    # Atom 0 is exact 0. For base idx k in 0..14:
    #   4*k + 1: +b_k
    #   4*k + 2: -b_k
    #   4*k + 3: +2*b_k
    #   4*k + 4: -2*b_k
    atom_int = [0]
    atom_flt = [0.0]
    base_idx = {}
    for k, (name, _) in enumerate(BASE_ORDER):
        base_idx[name] = k
        val = scalars[name]
        p1 = int(np.rint(val * SA))
        p2 = int(np.rint(2.0 * val * SA))
        atom_int.extend([p1, -p1, p2, -p2])
        atom_flt.extend([val, -val, 2.0 * val, -2.0 * val])

    def xd_atom(i: int, coord: int) -> tuple[int, int]:
        """Return (base_id +1..15 or 0, sign +1/-1) for (X_D i coord)."""
        layout: list[list[tuple[str | None, int]]] = [
            [(None, 1), (None, 1), ("one", 1)],
            [("xB", 1), ("yB", 1), ("uD", 1)],
            [("xB", 1), ("yB", -1), ("uD", 1)],
            [("xB", -1), ("yB", 1), ("uD", 1)],
            [("xB", -1), ("yB", -1), ("uD", 1)],
            [("sx", 1), (None, 1), ("zC", 1)],
            [("sx", -1), (None, 1), ("zC", 1)],
            [(None, 1), ("sy", 1), ("zD", 1)],
            [(None, 1), ("sy", -1), ("zD", 1)],
            [("xE", 1), ("yE", 1), ("zE", 1)],
            [("xE", 1), ("yE", -1), ("zE", 1)],
            [("xE", -1), ("yE", 1), ("zE", 1)],
            [("xE", -1), ("yE", -1), ("zE", 1)],
            [("xF", 1), (None, 1), ("zF", 1)],
            [("xF", -1), (None, 1), ("zF", 1)],
            [(None, 1), ("yG", 1), ("zG", 1)],
            [(None, 1), ("yG", -1), ("zG", 1)],
        ]
        name, sgn = layout[i][coord]
        if name is None:
            return (0, 1)
        return (base_idx[name] + 1, sgn)

    def make_atom(b1: int, sgn: int, mult2: bool = False) -> int:
        if b1 == 0:
            return 0
        k = b1 - 1
        if not mult2:
            return 4 * k + (1 if sgn > 0 else 2)
        return 4 * k + (3 if sgn > 0 else 4)

    atom_grid = np.zeros((54, 51), dtype=int)
    for idx, (i, j) in enumerate(DANZER_EDGES):
        for coord in range(3):
            b1_j, s_j = xd_atom(j, coord)
            b1_i, s_i = xd_atom(i, coord)
            atom_grid[idx, 3 * i + coord] = make_atom(b1_j, s_j, False)
            atom_grid[idx, 3 * j + coord] = make_atom(b1_i, s_i, False)
    for i in range(17):
        for coord in range(3):
            b1_i, s_i = xd_atom(i, coord)
            atom_grid[34 + i, 3 * i + coord] = make_atom(b1_i, s_i, True)
            # Row 51: 0, -z, +y ; Row 52: +z, 0, -x ; Row 53: -y, +x, 0
            if coord == 0:
                b1_z, s_z = xd_atom(i, 2)
                b1_y, s_y = xd_atom(i, 1)
                atom_grid[52, 3 * i + 0] = make_atom(b1_z, s_z, False)
                atom_grid[53, 3 * i + 0] = make_atom(b1_y, -s_y, False)
            elif coord == 1:
                b1_z, s_z = xd_atom(i, 2)
                b1_x, s_x = xd_atom(i, 0)
                atom_grid[51, 3 * i + 1] = make_atom(b1_z, -s_z, False)
                atom_grid[53, 3 * i + 1] = make_atom(b1_x, s_x, False)
            else:
                b1_y, s_y = xd_atom(i, 1)
                b1_x, s_x = xd_atom(i, 0)
                atom_grid[51, 3 * i + 2] = make_atom(b1_y, s_y, False)
                atom_grid[52, 3 * i + 2] = make_atom(b1_x, -s_x, False)

    a_float = np.zeros((54, 51), dtype=float)
    a0_int = np.zeros((54, 51), dtype=int)
    for r in range(54):
        for c in range(51):
            t = int(atom_grid[r, c])
            a_float[r, c] = atom_flt[t]
            a0_int[r, c] = atom_int[t]
    return atom_int, atom_grid, a_float, a0_int


def compute_orbit_residual_data(iv: dict[str, tuple[Fraction, Fraction]], w_list: list[Fraction]):
    """Compute exact Fraction enclosures for all 14 distinct orbit residual scalars."""
    def imul(a, b):
        ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        return (min(ps), max(ps))

    # Map each of the 17 vertices' coordinates to signed base symbols
    vert_sym: list[list[tuple[int, str] | None]] = [
        [None, None, (1, "one")],
        [(1, "xB"), (1, "yB"), (1, "uD")],
        [(1, "xB"), (-1, "yB"), (1, "uD")],
        [(-1, "xB"), (1, "yB"), (1, "uD")],
        [(-1, "xB"), (-1, "yB"), (1, "uD")],
        [(1, "sx"), None, (1, "zC")],
        [(-1, "sx"), None, (1, "zC")],
        [None, (1, "sy"), (1, "zD")],
        [None, (-1, "sy"), (1, "zD")],
        [(1, "xE"), (1, "yE"), (1, "zE")],
        [(1, "xE"), (-1, "yE"), (1, "zE")],
        [(-1, "xE"), (1, "yE"), (1, "zE")],
        [(-1, "xE"), (-1, "yE"), (1, "zE")],
        [(1, "xF"), None, (1, "zF")],
        [(-1, "xF"), None, (1, "zF")],
        [None, (1, "yG"), (1, "zG")],
        [None, (-1, "yG"), (1, "zG")],
    ]

    # Incidence list per vertex (matching DANZER_EDGES order)
    inc: list[list[tuple[int, int, Fraction]]] = [[] for _ in range(17)]
    for idx, (i, j) in enumerate(DANZER_EDGES):
        inc[i].append((idx, j, w_list[idx]))
        inc[j].append((idx, i, w_list[idx]))

    # Product intervals for uD * base (all signs exact)
    u_lo, u_hi = iv["uD"]
    ud_prod_iv: dict[str, tuple[Fraction, Fraction]] = {}
    for name, _ in BASE_ORDER:
        ud_prod_iv[name] = imul(iv["uD"], iv[name])

    # Exact representative vertices:
    # orbit reps: (label, vertex_idx, coords_indices, multiplicity)
    reps = [
        ("B", 1, [0, 1, 2], 4),
        ("C", 5, [0, 2], 2),
        ("D", 7, [1, 2], 2),
        ("E", 9, [0, 1, 2], 4),
        ("F", 13, [0, 2], 2),
        ("G", 15, [1, 2], 2),
    ]

    rep_bounds: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]] = {}
    res_sq_hi = Fraction(0)
    for _lbl, v_idx, coords, mult in reps:
        v_sq_hi = Fraction(0)
        for coord in coords:
            lo = Fraction(0)
            hi = Fraction(0)
            self_sym = vert_sym[v_idx][coord]
            for _, nbr, w in inc[v_idx]:
                nbr_sym = vert_sym[nbr][coord]
                if nbr_sym is not None:
                    s_n, name_n = nbr_sym
                    a_n, b_n = iv[name_n]
                    if s_n > 0:
                        lo += w * a_n
                        hi += w * b_n
                    else:
                        lo -= w * b_n
                        hi -= w * a_n
                if self_sym is not None:
                    s_s, name_s = self_sym
                    a_s, b_s = ud_prod_iv[name_s]
                    if s_s > 0:
                        lo -= w * b_s
                        hi -= w * a_s
                    else:
                        lo += w * a_s
                        hi += w * b_s
            m_hi = max(abs(lo), abs(hi))
            rep_bounds[(v_idx, coord)] = (lo, hi, m_hi)
            v_sq_hi += m_hi * m_hi
        res_sq_hi += mult * v_sq_hi

    return vert_sym, inc, ud_prod_iv, reps, rep_bounds, res_sq_hi


def verify_all_exact(emit_lean: bool = False) -> dict:
    assert len(DANZER_EDGES) == 34
    w_list: list[Fraction] = []
    for s, k in zip(ORBIT_SIZES, W_ORBIT_NUMS):
        w_list.extend([Fraction(k, W_DENOM)] * s)
    check_stress_certificate(DANZER_EDGES, w_list, W_MIN, C_CERT, ETA_CERT)

    iv, _ = coords_lean_intervals()
    vert_sym, inc, ud_prod_iv, reps, rep_bounds, res_sq_hi = compute_orbit_residual_data(iv, w_list)
    assert res_sq_hi <= ETA_CERT * ETA_CERT, f"residual sq too large: {float(res_sq_hi)}"

    _, _, scalars = exact_coords_float()
    atom_int, atom_grid, a_float, a0_int = atom_table_and_matrix(scalars)
    nonzero_count = int(np.count_nonzero(atom_grid))
    assert nonzero_count <= 400

    # Verify every atom interval matches its integer rounding to <= 1/SA
    for k, (name, _) in enumerate(BASE_ORDER):
        b_lo, b_hi = iv[name]
        q1 = Fraction(atom_int[4 * k + 1], SA)
        q2 = Fraction(atom_int[4 * k + 3], SA)
        assert max(abs(b_lo - q1), abs(b_hi - q1)) <= Fraction(1, SA), f"atom 1x err {name}"
        assert max(abs(2 * b_lo - q2), abs(2 * b_hi - q2)) <= Fraction(1, SA), f"atom 2x err {name}"

    b_float = np.linalg.pinv(a_float)
    b0_int = np.rint(b_float * SB).astype(int)
    spec_res = check_left_inverse_spectral_certificate(
        a0_int, b0_int, SA, SB, DELTA_B, DELTA_BA, DELTA_A
    )

    a_err_sq_hi = Fraction(nonzero_count, SA * SA)
    assert a_err_sq_hi <= DELTA_A * DELTA_A
    assert C_CERT <= spec_res["c_true"]

    # sqrt(34) <= 6, so W_MIN * C_CERT / 6 <= W_MIN * C_CERT / sqrt(34)
    kappa_lb = (W_MIN * C_CERT / 6 - ETA_CERT) / (1 - W_MIN)
    assert KAPPA_CERT <= kappa_lb
    assert R_CERT == min(Fraction(1), KAPPA_CERT / 2)
    assert Fraction(70) * DELTA_GRAM < R_CERT

    a0_cols: list[list[tuple[int, int]]] = [
        [(r, int(a0_int[r, c])) for r in range(54) if int(a0_int[r, c]) != 0]
        for c in range(51)
    ]
    assert all(len(col) <= 8 for col in a0_cols)

    if emit_lean:
        write_local_opt_cert_lean(
            iv=iv,
            ud_prod_iv=ud_prod_iv,
            inc=inc,
            reps=reps,
            rep_bounds=rep_bounds,
            atom_int=atom_int,
            a0_cols=a0_cols,
            b0_int=b0_int,
            b_frob_int_sq=spec_res["b_frob_int_sq"],
            ba_err_int_sq=spec_res["ba_err_int_sq"],
            nonzero_count=nonzero_count,
        )

    return {
        "w_min": W_MIN,
        "eta_sq_hi": res_sq_hi,
        "eta_cert": ETA_CERT,
        "b_frob_int_sq": spec_res["b_frob_int_sq"],
        "ba_err_int_sq": spec_res["ba_err_int_sq"],
        "a_err_sq_hi": a_err_sq_hi,
        "c_true": spec_res["c_true"],
        "c_cert": C_CERT,
        "kappa_cert": KAPPA_CERT,
        "r_cert": R_CERT,
        "delta_gram": DELTA_GRAM,
        "nonzero_a0": nonzero_count,
    }


def _lean_rat(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℝ)"
    return f"({q.numerator} / {q.denominator} : ℝ)"


def write_local_opt_cert_lean(
    *,
    iv: dict[str, tuple[Fraction, Fraction]],
    ud_prod_iv: dict[str, tuple[Fraction, Fraction]],
    inc: list[list[tuple[int, int, Fraction]]],
    reps: list[tuple[str, int, list[int], int]],
    rep_bounds: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]],
    atom_int: list[int],
    a0_cols: list[list[tuple[int, int]]],
    b0_int: np.ndarray,
    b_frob_int_sq: int,
    ba_err_int_sq: int,
    nonzero_count: int,
) -> None:
    lines: list[str] = []
    lines.append("""import TammesContactGraphs.LocalOpt.Jamming
import TammesContactGraphs.Danzer17.Separation
import Mathlib.Data.Fin.VecNotation

/-!
# Exact rational stress and left-inverse spectral certificates for Danzer's `N = 17` configuration

Generated deterministically by `scripts/verify_m4_certificates.py --emit-lean`.
All integer Frobenius norm checks use row-split pure kernel `decide` (`zero` `native_decide`,
`zero` `sorry`), and the stress residual and spectral perturbation bounds derive directly from
`Coords.lean` outward rational intervals.
-/

namespace TammesContactGraphs.Danzer17

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open TammesContactGraphs.LocalOpt

/-- Verified 9-orbit rational equilibrium stress weights (denominator `10^7`, summing to `1`). -/
def wOrbitHat (e : Fin 17 × Fin 17) : ℝ :=
  if (e.1 = 0 ∧ (e.2 = 1 ∨ e.2 = 2 ∨ e.2 = 3 ∨ e.2 = 4)) then (303832 / 10000000 : ℝ)
  else if ((e.1 = 1 ∨ e.1 = 2) ∧ e.2 = 5) ∨ ((e.1 = 3 ∨ e.1 = 4) ∧ e.2 = 6) then (381807 / 10000000 : ℝ)
  else if ((e.1 = 1 ∨ e.1 = 3) ∧ e.2 = 7) ∨ ((e.1 = 2 ∨ e.1 = 4) ∧ e.2 = 8) then (317939 / 10000000 : ℝ)
  else if (e.1 = 5 ∧ (e.2 = 9 ∨ e.2 = 10)) ∨ (e.1 = 6 ∧ (e.2 = 11 ∨ e.2 = 12)) then (366758 / 10000000 : ℝ)
  else if (e.1 = 7 ∧ (e.2 = 9 ∨ e.2 = 11)) ∨ (e.1 = 8 ∧ (e.2 = 10 ∨ e.2 = 12)) then (349843 / 10000000 : ℝ)
  else if (e.1 = 5 ∧ e.2 = 13) ∨ (e.1 = 6 ∧ e.2 = 14) then (311024 / 10000000 : ℝ)
  else if ((e.1 = 9 ∨ e.1 = 10) ∧ e.2 = 13) ∨ ((e.1 = 11 ∨ e.1 = 12) ∧ e.2 = 14) then (94243 / 10000000 : ℝ)
  else if ((e.1 = 9 ∨ e.1 = 11) ∧ e.2 = 15) ∨ ((e.1 = 10 ∨ e.1 = 12) ∧ e.2 = 16) then (256880 / 10000000 : ℝ)
  else if ((e.1 = 13 ∨ e.1 = 14) ∧ (e.2 = 15 ∨ e.2 = 16)) then (273186 / 10000000 : ℝ)
  else 0

/-- Canonical `34`-edge `Finset` matching `danzerContactPairs`. -/
def danzerEdgesFinset : Finset (Fin 17 × Fin 17) :=
  danzerContactPairs.toFinset

def wMinHat : ℝ := 94243 / 10000000
def etaHat : ℝ := 1 / 500000
def cHat : ℝ := 1 / 12
def kappaDanzer : ℝ := 1 / 8000
def rDanzer : ℝ := min 1 (kappaDanzer / 2)
def deltaGramDanzer : ℝ := 1 / 2000000

theorem danzerEdgesFinset_card : danzerEdgesFinset.card = 34 := by
  decide

theorem danzerEdgesFinset_nonempty : danzerEdgesFinset.Nonempty := by
  rw [← Finset.card_pos, danzerEdgesFinset_card]
  norm_num

private theorem danzerContactPairs_mem_edge :
    danzerContactPairs.all (fun e => danzerContactEdge e.1 e.2) = true := by
  decide

private theorem danzerContactPairs_irrefl :
    danzerContactPairs.all (fun e => decide (e.1 ≠ e.2)) = true := by
  decide

theorem danzerEdgesFinset_mem_edge {e : Fin 17 × Fin 17} (he : e ∈ danzerEdgesFinset) :
    danzerContactEdge e.1 e.2 = true := by
  simp only [danzerEdgesFinset, List.mem_toFinset] at he
  exact List.all_eq_true.mp danzerContactPairs_mem_edge e he

theorem danzerEdgesFinset_irrefl {e : Fin 17 × Fin 17} (he : e ∈ danzerEdgesFinset) :
    e.1 ≠ e.2 := by
  simp only [danzerEdgesFinset, List.mem_toFinset] at he
  exact of_decide_eq_true (List.all_eq_true.mp danzerContactPairs_irrefl e he)

theorem wMinHat_range : 0 < wMinHat ∧ wMinHat < 1 := by
  norm_num [wMinHat]

theorem wOrbitHat_lb {e : Fin 17 × Fin 17} (he : e ∈ danzerEdgesFinset) :
    wMinHat ≤ wOrbitHat e := by
  simp only [danzerEdgesFinset, List.mem_toFinset, danzerContactPairs, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    norm_num [wOrbitHat, wMinHat]

theorem wOrbitHat_sum : ∑ e ∈ danzerEdgesFinset, wOrbitHat e = 1 := by
  have hnd : danzerContactPairs.Nodup := by decide
  rw [danzerEdgesFinset, List.sum_toFinset _ hnd]
  simp only [danzerContactPairs]
  norm_num [wOrbitHat]

/-! ## Coordinate and product enclosures at `uD` -/

private theorem mkVec_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkVec x₁ y₁ z₁ + mkVec x₂ y₂ z₂ = mkVec (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext k; fin_cases k <;> simp [mkVec]

private theorem mkVec_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkVec x₁ y₁ z₁ - mkVec x₂ y₂ z₂ = mkVec (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext k; fin_cases k <;> simp [mkVec]

private theorem mkVec_smul (c x y z : ℝ) :
    c • mkVec x y z = mkVec (c * x) (c * y) (c * z) := by
  ext k; fin_cases k <;> simp [mkVec, smul_eq_mul]

private theorem norm_sq_mkVec (x y z : ℝ) :
    ‖mkVec x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_E3_eq]; simp [mkVec]

private theorem mul_pos_pos_Icc {a b a0 a1 b0 b1 L U : ℝ}
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (ha : a0 ≤ a ∧ a ≤ a1) (hb : b0 ≤ b ∧ b ≤ b1)
    (hL : L = a0 * b0) (hU : U = a1 * b1) :
    L ≤ a * b ∧ a * b ≤ U := by
  subst hL hU
  constructor <;> nlinarith

private theorem mul_pos_neg_Icc {a b a0 a1 b0 b1 L U : ℝ}
    (ha0 : 0 ≤ a0) (hb1 : b1 ≤ 0) (ha : a0 ≤ a ∧ a ≤ a1) (hb : b0 ≤ b ∧ b ≤ b1)
    (hL : L = a1 * b0) (hU : U = a0 * b1) :
    L ≤ a * b ∧ a * b ≤ U := by
  subst hL hU
  constructor <;> nlinarith

theorem sx_uD_bounds : (999316 / 1000000 : ℝ) ≤ sx uD ∧ sx uD ≤ (999318 / 1000000 : ℝ) := by
  have hlo_sq : (999316 / 1000000 : ℝ) ^ 2 ≤ sx2 uD := by
    linarith [sx2_uD_bounds.1, show (999316 / 1000000 : ℝ) ^ 2 ≤ 998634 / 1000000 by norm_num]
  have hhi_sq : sx2 uD ≤ (999318 / 1000000 : ℝ) ^ 2 := by
    linarith [sx2_uD_bounds.2, show (998635 / 1000000 : ℝ) ≤ (999318 / 1000000 : ℝ) ^ 2 by norm_num]
  constructor
  · calc (999316 / 1000000 : ℝ) = Real.sqrt ((999316 / 1000000 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (sx2 uD) := Real.sqrt_le_sqrt hlo_sq
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, hhi_sq⟩

theorem sy_uD_bounds : (969458 / 1000000 : ℝ) ≤ sy uD ∧ sy uD ≤ (969461 / 1000000 : ℝ) := by
  have hlo_sq : (969458 / 1000000 : ℝ) ^ 2 ≤ sy2 uD := by
    linarith [sy2_uD_bounds.1, show (969458 / 1000000 : ℝ) ^ 2 ≤ 939850 / 1000000 by norm_num]
  have hhi_sq : sy2 uD ≤ (969461 / 1000000 : ℝ) ^ 2 := by
    linarith [sy2_uD_bounds.2, show (939853 / 1000000 : ℝ) ≤ (969461 / 1000000 : ℝ) ^ 2 by norm_num]
  constructor
  · calc (969458 / 1000000 : ℝ) = Real.sqrt ((969458 / 1000000 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (sy2 uD) := Real.sqrt_le_sqrt hlo_sq
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, hhi_sq⟩
""")

    lines.append("""private theorem one_uD_bounds : (1 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ) := ⟨le_rfl, le_rfl⟩""")
    # Product bounds for xB, yB, xE, yE, xF, yG
    prod_specs = [
        ("xB_bounds", "rxB uD * sx uD", "rxB_uD_bounds", "sx_uD_bounds", "xB"),
        ("yB_bounds", "ryB uD * sy uD", "ryB_uD_bounds", "sy_uD_bounds", "yB"),
        ("xE_bounds", "rxE uD * sx uD", "rxE_uD_bounds", "sx_uD_bounds", "xE"),
        ("yE_bounds", "ryE uD * sy uD", "ryE_uD_bounds", "sy_uD_bounds", "yE"),
        ("xF_bounds", "rxF uD * sx uD", "rxF_uD_bounds", "sx_uD_bounds", "xF"),
        ("yG_bounds", "ryG uD * sy uD", "ryG_uD_bounds", "sy_uD_bounds", "yG"),
    ]
    for thm_name, expr, ha, hb, key in prod_specs:
        lo, hi = iv[key]
        lines.append(f"""private theorem {thm_name} :
    {_lean_rat(lo)} ≤ {expr} ∧ {expr} ≤ {_lean_rat(hi)} :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) {ha} {hb} (by norm_num) (by norm_num)
""")

    base_thm = {
        "one": "one_uD_bounds",
        "uD": "uD_bounds",
        "zC": "zC_uD_bounds",
        "zD": "zD_uD_bounds",
        "zE": "zE_uD_bounds",
        "zF": "zF_uD_bounds",
        "zG": "zG_uD_bounds",
        "sx": "sx_uD_bounds",
        "sy": "sy_uD_bounds",
        "xB": "xB_bounds",
        "yB": "yB_bounds",
        "xE": "xE_bounds",
        "yE": "yE_bounds",
        "xF": "xF_bounds",
        "yG": "yG_bounds",
    }

    # uD * base bounds
    for name, expr in BASE_ORDER:
        lo, hi = ud_prod_iv[name]
        if BASE_SIGNS[name] > 0:
            lines.append(f"""private theorem uD_{name}_bounds :
    {_lean_rat(lo)} ≤ uD * ({expr}) ∧ uD * ({expr}) ≤ {_lean_rat(hi)} :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds {base_thm[name]} (by norm_num) (by norm_num)
""")
        else:
            lines.append(f"""private theorem uD_{name}_bounds :
    {_lean_rat(lo)} ≤ uD * ({expr}) ∧ uD * ({expr}) ≤ {_lean_rat(hi)} :=
  mul_pos_neg_Icc (by norm_num) (by norm_num) uD_bounds {base_thm[name]} (by norm_num) (by norm_num)
""")

    # Edge weights
    lines.append("/-! ## Edge-weight evaluation and stress residual certificate (`η = 1 / 500000`) -/\n")
    for idx, (a, b) in enumerate(DANZER_EDGES):
        w_num = [k for s, k in zip(ORBIT_SIZES, W_ORBIT_NUMS) for _ in range(s)][idx]
        lines.append(
            f"private theorem wEdge_{a}_{b} : wOrbitHat ({a}, {b}) = ({w_num} / 10000000 : ℝ) := by norm_num [wOrbitHat]"
        )

    lines.append("""
private theorem filter_sphStressResidual (i : Fin 17) (S : Finset (Fin 17 × Fin 17))
    (hS : S = danzerEdgesFinset.filter (fun e => decide (e.1 = i ∨ e.2 = i))) :
    sphStressResidual X_D uD danzerEdgesFinset wOrbitHat i =
      ∑ e ∈ S, wOrbitHat e •
        ((if e.1 = i then X_D e.2 - uD • X_D e.1 else 0) +
         (if e.2 = i then X_D e.1 - uD • X_D e.2 else 0)) := by
  rw [sphStressResidual, hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e.1 = i ∨ e.2 = i
  · simp [h]
  · push Not at h
    simp [h.1, h.2]
""")

    # Representative C2v residual scalar definitions and bounds
    base_expr_map = dict(BASE_ORDER)

    def rep_expr(v_idx: int, coord: int) -> str:
        # Vertex signs match coords_lean_intervals
        vert_signs = [
            ("0", "0", "1"),
            ("rxB uD * sx uD", "ryB uD * sy uD", "uD"),
            ("rxB uD * sx uD", "-(ryB uD * sy uD)", "uD"),
            ("-(rxB uD * sx uD)", "ryB uD * sy uD", "uD"),
            ("-(rxB uD * sx uD)", "-(ryB uD * sy uD)", "uD"),
            ("1 * sx uD", "0", "zC uD"),
            ("-(1 * sx uD)", "0", "zC uD"),
            ("0", "1 * sy uD", "zD uD"),
            ("0", "-(1 * sy uD)", "zD uD"),
            ("rxE uD * sx uD", "ryE uD * sy uD", "zE uD"),
            ("rxE uD * sx uD", "-(ryE uD * sy uD)", "zE uD"),
            ("-(rxE uD * sx uD)", "ryE uD * sy uD", "zE uD"),
            ("-(rxE uD * sx uD)", "-(ryE uD * sy uD)", "zE uD"),
            ("rxF uD * sx uD", "0", "zF uD"),
            ("-(rxF uD * sx uD)", "0", "zF uD"),
            ("0", "1 * sy uD * ryG uD / 1", ""), # handled explicitly below
        ]
        # Clean exact coordinate strings matching X_D_0..X_D_16
        coords_str = [
            ["0", "0", "1"],
            ["rxB uD * sx uD", "ryB uD * sy uD", "uD"],
            ["rxB uD * sx uD", "-(ryB uD * sy uD)", "uD"],
            ["-(rxB uD * sx uD)", "ryB uD * sy uD", "uD"],
            ["-(rxB uD * sx uD)", "-(ryB uD * sy uD)", "uD"],
            ["rxC uD * sx uD", "0", "zC uD"],
            ["-(rxC uD * sx uD)", "0", "zC uD"],
            ["0", "ryD uD * sy uD", "zD uD"],
            ["0", "-(ryD uD * sy uD)", "zD uD"],
            ["rxE uD * sx uD", "ryE uD * sy uD", "zE uD"],
            ["rxE uD * sx uD", "-(ryE uD * sy uD)", "zE uD"],
            ["-(rxE uD * sx uD)", "ryE uD * sy uD", "zE uD"],
            ["-(rxE uD * sx uD)", "-(ryE uD * sy uD)", "zE uD"],
            ["rxF uD * sx uD", "0", "zF uD"],
            ["-(rxF uD * sx uD)", "0", "zF uD"],
            ["0", "ryG uD * sy uD", "zG uD"],
            ["0", "-(ryG uD * sy uD)", "zG uD"],
        ]
        terms = []
        s_str = coords_str[v_idx][coord]
        for _, nbr, w in inc[v_idx]:
            n_str = coords_str[nbr][coord]
            terms.append(f"{_lean_rat(w)} * (({n_str}) - uD * ({s_str}))")
        return " + ".join(terms)

    def rep_hyps(v_idx: int) -> list[str]:
        hyps = set()
        self_sym_row = [
            [None, None, "one"],
            ["xB", "yB", "uD"],
            ["xB", "yB", "uD"],
            ["xB", "yB", "uD"],
            ["xB", "yB", "uD"],
            ["sx", None, "zC"],
            ["sx", None, "zC"],
            [None, "sy", "zD"],
            [None, "sy", "zD"],
            ["xE", "yE", "zE"],
            ["xE", "yE", "zE"],
            ["xE", "yE", "zE"],
            ["xE", "yE", "zE"],
            ["xF", None, "zF"],
            ["xF", None, "zF"],
            [None, "yG", "zG"],
            [None, "yG", "zG"],
        ]
        for coord in range(3):
            s_name = self_sym_row[v_idx][coord]
            if s_name is not None:
                hyps.add(f"uD_{s_name}_bounds")
                hyps.add(base_thm[s_name])
            for _, nbr, _ in inc[v_idx]:
                n_name = self_sym_row[nbr][coord]
                if n_name is not None:
                    hyps.add(base_thm[n_name])
        return sorted(hyps)

    coord_names = ["x", "y", "z"]
    for lbl, v_idx, coords, _mult in reps:
        hyps_str = ", ".join(rep_hyps(v_idx))
        for coord in coords:
            cname = f"res_{lbl}_{coord_names[coord]}"
            expr = rep_expr(v_idx, coord)
            lo, hi, m_hi = rep_bounds[(v_idx, coord)]
            lines.append(f"private def {cname} : ℝ := {expr}")
            rx_ry = [tok for tok in ("rxC", "ryD") if tok in expr]
            simp_rx = f"  simp only [{', '.join(rx_ry)}]\n" if rx_ry else ""
            lines.append(f"""private theorem {cname}_abs_le : |{cname}| ≤ {_lean_rat(m_hi)} := by
  unfold {cname}
{simp_rx}  rw [abs_le]
  constructor <;> linarith [{hyps_str}]
""")

    # Express every vertex i in Fin 17 residual norm^2 via List.sum_toFinset (nodup)
    lines.append("""private theorem filter_sphStressResidual_list (i : Fin 17) (L : List (Fin 17 × Fin 17))
    (hnd : L.Nodup)
    (hS : L.toFinset = danzerEdgesFinset.filter (fun e => decide (e.1 = i ∨ e.2 = i))) :
    sphStressResidual X_D uD danzerEdgesFinset wOrbitHat i =
      (L.map fun e => wOrbitHat e •
        ((if e.1 = i then X_D e.2 - uD • X_D e.1 else 0) +
         (if e.2 = i then X_D e.1 - uD • X_D e.2 else 0))).sum := by
  rw [filter_sphStressResidual i L.toFinset hS, List.sum_toFinset _ hnd]
""")

    lines.append("private theorem res_0_norm_sq :")
    lines.append("    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 0‖ ^ 2 = 0 := by")
    lines.append("  have hnd : ([(0, 1), (0, 2), (0, 3), (0, 4)] : List (Fin 17 × Fin 17)).Nodup := by decide")
    lines.append("  have hS : ([(0, 1), (0, 2), (0, 3), (0, 4)] : List (Fin 17 × Fin 17)).toFinset =")
    lines.append("      danzerEdgesFinset.filter (fun e => decide (e.1 = 0 ∨ e.2 = 0)) := by decide")
    lines.append("  rw [filter_sphStressResidual_list 0 _ hnd hS]")
    lines.append("  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]")
    lines.append("  simp only [show ((1 : Fin 17) = 0 ↔ False) from by decide,")
    lines.append("    show ((2 : Fin 17) = 0 ↔ False) from by decide, show ((3 : Fin 17) = 0 ↔ False) from by decide,")
    lines.append("    show ((4 : Fin 17) = 0 ↔ False) from by decide, ite_true, ite_false, add_zero]")
    lines.append("  rw [wEdge_0_1, wEdge_0_2, wEdge_0_3, wEdge_0_4]")
    lines.append("  simp only [X_D_0, X_D_1, X_D_2, X_D_3, X_D_4, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]")
    lines.append("  ring\n")

    # Emit vertex residual norm^2 bounds for vertices 1..16
    vert_rep_info = [
        None,
        ("B", (+1, +1, +1), "res_B_x", "res_B_y", "res_B_z"),
        ("B", (+1, -1, +1), "res_B_x", "res_B_y", "res_B_z"),
        ("B", (-1, +1, +1), "res_B_x", "res_B_y", "res_B_z"),
        ("B", (-1, -1, +1), "res_B_x", "res_B_y", "res_B_z"),
        ("C", (+1, 0, +1), "res_C_x", None, "res_C_z"),
        ("C", (-1, 0, +1), "res_C_x", None, "res_C_z"),
        ("D", (0, +1, +1), None, "res_D_y", "res_D_z"),
        ("D", (0, -1, +1), None, "res_D_y", "res_D_z"),
        ("E", (+1, +1, +1), "res_E_x", "res_E_y", "res_E_z"),
        ("E", (+1, -1, +1), "res_E_x", "res_E_y", "res_E_z"),
        ("E", (-1, +1, +1), "res_E_x", "res_E_y", "res_E_z"),
        ("E", (-1, -1, +1), "res_E_x", "res_E_y", "res_E_z"),
        ("F", (+1, 0, +1), "res_F_x", None, "res_F_z"),
        ("F", (-1, 0, +1), "res_F_x", None, "res_F_z"),
        ("G", (0, +1, +1), None, "res_G_y", "res_G_z"),
        ("G", (0, -1, +1), None, "res_G_y", "res_G_z"),
    ]
    for v_idx in range(1, 17):
        lbl, signs, nx, ny, nz = vert_rep_info[v_idx]  # type: ignore
        edges_v = [DANZER_EDGES[idx] for idx, _, _ in inc[v_idx]]
        edges_lit = ", ".join(f"({a}, {b})" for a, b in edges_v)
        lines.append(f"private theorem res_{v_idx}_norm_sq :")
        sq_terms = [f"{nm} ^ 2" for nm in (nx, ny, nz) if nm is not None]
        lines.append(f"    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat {v_idx}‖ ^ 2 = {' + '.join(sq_terms)} := by")
        lines.append(f"  have hnd : ([{edges_lit}] : List (Fin 17 × Fin 17)).Nodup := by decide")
        lines.append(f"  have hS : ([{edges_lit}] : List (Fin 17 × Fin 17)).toFinset =")
        lines.append(f"      danzerEdgesFinset.filter (fun e => decide (e.1 = {v_idx} ∨ e.2 = {v_idx})) := by decide")
        lines.append(f"  rw [filter_sphStressResidual_list {v_idx} _ hnd hS]")
        lines.append("  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]")
        involved = sorted({a for a, _ in edges_v} | {b for _, b in edges_v})
        dec_eqs = [f"show (({x} : Fin 17) = {v_idx} ↔ False) from by decide" for x in involved if x != v_idx]
        zero_adds = []
        if any(b == v_idx for _, b in edges_v):
            zero_adds.append("zero_add")
        if any(a == v_idx for a, _ in edges_v):
            zero_adds.append("add_zero")
        simp_args = dec_eqs + ["ite_true", "ite_false"] + zero_adds
        lines.append(f"  simp only [{', '.join(simp_args)}]")
        w_thms = ", ".join(f"wEdge_{a}_{b}" for a, b in edges_v)
        xd_thms = ", ".join(f"X_D_{x}" for x in involved)
        lines.append(f"  rw [{w_thms}]")
        lines.append(f"  simp only [{xd_thms}, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]")
        unfold_nms = " ".join(nm for nm in (nx, ny, nz) if nm is not None)
        lines.append(f"  unfold {unfold_nms}")
        rx_ry_v = []
        if lbl in ("B", "C", "E", "F"):
            rx_ry_v.append("rxC")
        if lbl in ("B", "D", "E"):
            rx_ry_v.append("ryD")
        if rx_ry_v:
            lines.append(f"  simp only [{', '.join(rx_ry_v)}]")
        lines.append("  ring\n")

    lines.append("""private theorem sum_fin17_eq (g : Fin 17 → ℝ) :
    ∑ i : Fin 17, g i =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 +
        (g 9 + (g 10 + (g 11 + (g 12 + (g 13 + (g 14 + (g 15 + g 16))))))))))))))) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl
""")

    # Assemble res_uD_le_eta
    lines.append("theorem res_uD_le_eta :")
    lines.append("    l2Norm (sphStressResidual X_D uD danzerEdgesFinset wOrbitHat) ≤ etaHat := by")
    lines.append("  refine l2Norm_le_of_sq_le (by norm_num [etaHat]) ?_")
    lines.append("  rw [l2NormSq, sum_fin17_eq, res_0_norm_sq, " + ", ".join(f"res_{k}_norm_sq" for k in range(1, 17)) + "]")
    for lbl, v_idx, coords, _ in reps:
        for coord in coords:
            cname = f"res_{lbl}_{coord_names[coord]}"
            _, _, m_hi = rep_bounds[(v_idx, coord)]
            lines.append(f"""  have hsq_{cname} : {cname} ^ 2 ≤ ({_lean_rat(m_hi)}) ^ 2 := by
    rw [← sq_abs {cname}]
    exact pow_le_pow_left₀ (abs_nonneg _) {cname}_abs_le 2""")
    sq_hyps = ", ".join(
        f"hsq_res_{lbl}_{coord_names[coord]}"
        for lbl, _, coords, _ in reps
        for coord in coords
    )
    orbit_sq_sum = " + ".join(
        f"{mult} * ({' + '.join(f'({_lean_rat(rep_bounds[(v_idx, c)][2])}) ^ 2' for c in coords)})"
        for _lbl, v_idx, coords, mult in reps
    )
    lines.append(f"  have hnum : {orbit_sq_sum} ≤ etaHat ^ 2 := by norm_num [etaHat]")
    lines.append(f"  linarith [{sq_hyps}, hnum]\n")

    # Matrix A0, B0, Frobenius checks
    lines.append("""/-! ## Sparse quantized `A0` (`SA = 10000`) and left-inverse `B0` (`SB = 1000`) -/

def lookupRow : Nat → List Int → Int
  | _, [] => 0
  | 0, x :: _ => x
  | n + 1, _ :: xs => lookupRow n xs

def getRowList : Nat → List (List Int) → List Int
  | _, [] => []
  | 0, x :: _ => x
  | n + 1, _ :: xs => getRowList n xs

def getColList : Nat → List (List (Nat × Int)) → List (Nat × Int)
  | _, [] => []
  | 0, x :: _ => x
  | n + 1, _ :: xs => getColList n xs

def lookupCol : Nat → List (Nat × Int) → Int
  | _, [] => 0
  | r, (k, v) :: rest => if r == k then v else lookupCol r rest

def sparseDot (row : List Int) : List (Nat × Int) → Int
  | [] => 0
  | (r, v) :: rest => lookupRow r row * v + sparseDot row rest

def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

def rowResSqAux (i : Nat) (row : List Int) : Nat → List (List (Nat × Int)) → Int
  | _, [] => 0
  | j, c :: cs =>
    let d := (if i == j then (10000000 : Int) else 0) - sparseDot row c
    d * d + rowResSqAux i row (j + 1) cs

def rowResSq (i : Nat) (row : List Int) (cols : List (List (Nat × Int))) : Int :=
  rowResSqAux i row 0 cols

private theorem lookupCol_eq_zero (k : Nat) :
    ∀ (col : List (Nat × Int)), k ∉ col.map Prod.fst → lookupCol k col = 0
  | [], _ => rfl
  | (k1, _) :: xs, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : k ≠ k1 := h.1
      have hb : (k == k1) = false := beq_false_of_ne hne
      simp [lookupCol, hb, lookupCol_eq_zero k xs h.2]

private theorem sumLookupCol (row : List Int) (col : List (Nat × Int))
    (hlt : ∀ p ∈ col, p.1 < 54)
    (hnd : (col.map Prod.fst).Nodup) :
    (∑ r : Fin 54, ((lookupRow r.1 row : ℝ) * (lookupCol r.1 col : ℝ))) =
      (sparseDot row col : ℝ) := by
  induction col with
  | nil => simp [lookupCol, sparseDot]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk54 : k < 54 := hlt (k, v) List.mem_cons_self
    have htl_lt : ∀ p ∈ tl, p.1 < 54 := fun p hm => hlt p (List.mem_cons_of_mem _ hm)
    have hnd_cons : k ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hnd
    have htl_nd : (tl.map Prod.fst).Nodup := hnd_cons.2
    have hnot_mem : k ∉ tl.map Prod.fst := hnd_cons.1
    have ih' := ih htl_lt htl_nd
    have hlookup_k_tl : lookupCol k tl = 0 := lookupCol_eq_zero k tl hnot_mem
    let kf : Fin 54 := ⟨k, hk54⟩
    have hk_term : (∑ r : Fin 54, (lookupRow r.1 row : ℝ) * (lookupCol r.1 ((k, v) :: tl) : ℝ)) =
        (lookupRow k row : ℝ) * (v : ℝ) +
          ∑ r ∈ Finset.univ.erase kf, (lookupRow r.1 row : ℝ) * (lookupCol r.1 tl : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kf)]
      congr 1
      · simp [kf, lookupCol]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r.1 ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have hb : (r.1 == k) = false := beq_false_of_ne hne
        simp [lookupCol, hb]
    have htl_term : (∑ r : Fin 54, (lookupRow r.1 row : ℝ) * (lookupCol r.1 tl : ℝ)) =
        ∑ r ∈ Finset.univ.erase kf, (lookupRow r.1 row : ℝ) * (lookupCol r.1 tl : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kf)]
      simp [kf, hlookup_k_tl]
    have hcol_split : (∑ r : Fin 54, (lookupRow r.1 row : ℝ) * (lookupCol r.1 ((k, v) :: tl) : ℝ)) =
        (lookupRow k row : ℝ) * (v : ℝ) +
          ∑ r : Fin 54, (lookupRow r.1 row : ℝ) * (lookupCol r.1 tl : ℝ) := by
      linarith
    rw [hcol_split, ih']
    simp [sparseDot]

private theorem getColList_mem : ∀ (j : ℕ) (cs : List (List (Nat × Int))),
    j < cs.length → getColList j cs ∈ cs
  | _, [], hj => absurd hj (Nat.not_lt_zero _)
  | 0, _ :: _, _ => List.mem_cons_self
  | n + 1, _ :: xs, hj => List.mem_cons_of_mem _ (getColList_mem n xs (Nat.lt_of_succ_lt_succ hj))

private theorem getRowList_len : ∀ (i : ℕ) (rs : List (List Int)),
    (∀ r ∈ rs, r.length = 54) → i < rs.length → (getRowList i rs).length = 54
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | 0, x :: _, hall, _ => hall x List.mem_cons_self
  | n + 1, _ :: xs, hall, hi =>
      getRowList_len n xs (fun r hr => hall r (List.mem_cons_of_mem _ hr))
        (Nat.lt_of_succ_lt_succ hi)

private theorem listSumSq_eq_sum_fin :
    ∀ (n : ℕ) (l : List Int), l.length = n →
      (listSumSq l : ℝ) = ∑ r : Fin n, (lookupRow r.1 l : ℝ) ^ 2
  | 0, [], _ => by simp [listSumSq]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | n + 1, x :: xs, hl => by
      have hl' : xs.length = n := by simpa using hl
      have ih := listSumSq_eq_sum_fin n xs hl'
      rw [listSumSq, Fin.sum_univ_succ]
      simp only [Int.cast_add, Int.cast_mul, Fin.val_zero, Fin.val_succ, lookupRow]
      rw [ih]
      simp [sq]

private theorem rowResSqAux_eq_sum (i : Fin 51) (row : List Int) :
    ∀ (n k : ℕ) (cs : List (List (Nat × Int))), cs.length = n →
      (rowResSqAux i.1 row k cs : ℝ) =
        ∑ j : Fin n, (((if i.1 = k + j.1 then (10000000 : Int) else 0) -
          sparseDot row (getColList j.1 cs) : Int) : ℝ) ^ 2
  | 0, _, [], _ => by simp [rowResSqAux]
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], h => by simp at h
  | n + 1, k, c :: cs, hlen => by
      have hlen' : cs.length = n := by simpa using hlen
      have ih := rowResSqAux_eq_sum i row n (k + 1) cs hlen'
      have hite : (if (i.1 == k) = true then (10000000 : Int) else 0) =
          if i.1 = k then (10000000 : Int) else 0 := by simp [beq_iff_eq]
      have hd0 :
          ((((if i.1 == k then (10000000 : Int) else 0) - sparseDot row c) *
            ((if i.1 == k then (10000000 : Int) else 0) - sparseDot row c) : Int) : ℝ) =
            (((if i.1 = k + (0 : Fin (n + 1)).1 then (10000000 : Int) else 0) -
              sparseDot row (getColList (0 : Fin (n + 1)).1 (c :: cs)) : Int) : ℝ) ^ 2 := by
        simp only [Fin.val_zero, add_zero, getColList, hite, Int.cast_mul, sq]
      have htail : (∑ j : Fin n,
          (((if i.1 = (k + 1) + j.1 then (10000000 : Int) else 0) -
            sparseDot row (getColList j.1 cs) : Int) : ℝ) ^ 2) =
          ∑ j : Fin n,
            (((if i.1 = k + j.succ.1 then (10000000 : Int) else 0) -
              sparseDot row (getColList j.succ.1 (c :: cs)) : Int) : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hk : (k + 1) + j.1 = k + j.succ.1 := by simp [Fin.val_succ]; omega
        rw [hk]
        rfl
      rw [rowResSqAux, Int.cast_add, ih, Fin.sum_univ_succ, hd0, htail]
""")

    for i in range(51):
        row_str = ", ".join(str(int(x)) for x in b0_int[i])
        lines.append(f"private def b0Row{i} : List Int := [{row_str}]")
    lines.append("def B0Rows : List (List Int) := [")
    lines.append("  " + ", ".join(f"b0Row{i}" for i in range(51)))
    lines.append("]\n")

    lines.append("def A0Cols : List (List (Nat × Int)) := [")
    for j in range(51):
        col_str = ", ".join(f"({r}, {v})" for r, v in a0_cols[j])
        sep = "," if j < 50 else ""
        lines.append(f"  [{col_str}]{sep}")
    lines.append("]\n")

    lines.append("""def B0Int (i : Fin 51) (r : Fin 54) : Int :=
  lookupRow r.1 (getRowList i.1 B0Rows)

def A0Int (r : Fin 54) (j : Fin 51) : Int :=
  lookupCol r.1 (getColList j.1 A0Cols)

def B0Mat : Matrix (Fin 51) (Fin 54) ℝ :=
  Matrix.of fun i r => (B0Int i r : ℝ) / 1000

def A0Mat : Matrix (Fin 54) (Fin 51) ℝ :=
  Matrix.of fun r j => (A0Int r j : ℝ) / 10000

private theorem A0Cols_len : A0Cols.length = 51 := by decide
private theorem B0Rows_len : B0Rows.length = 51 := by decide
private theorem A0Cols_keys_lt : ∀ col ∈ A0Cols, ∀ p ∈ col, p.1 < 54 := by decide
private theorem A0Cols_nodup : ∀ col ∈ A0Cols, (col.map Prod.fst).Nodup := by decide
""")

    # Per-row pure kernel decide checks for B0 row length and ||B0||_F^2 <= (21/2)^2
    b_row_sqs = [int(sum(int(x) ** 2 for x in b0_int[i])) for i in range(51)]
    assert sum(b_row_sqs) == b_frob_int_sq
    for i in range(51):
        lines.append(f"private theorem b0_len_{i} : b0Row{i}.length = 54 := by decide")
    lines.append("private theorem B0Rows_row_len (r : List Int) (hr : r ∈ B0Rows) : r.length = 54 := by")
    lines.append("  simp only [B0Rows, List.mem_cons, List.not_mem_nil, or_false] at hr")
    lines.append("  rcases hr with " + " | ".join(["rfl"] * 51))
    for i in range(51):
        lines.append(f"  · exact b0_len_{i}")
    lines.append("private theorem B0Rows_getD_len (i : Fin 51) : (getRowList i.1 B0Rows).length = 54 :=")
    lines.append("  getRowList_len i.1 B0Rows B0Rows_row_len (by rw [B0Rows_len]; exact i.2)\n")

    lines.append(f"private def b0RowBounds : List Int := [{', '.join(str(s) for s in b_row_sqs)}]")
    for i in range(51):
        lines.append(f"private theorem b0_row_{i} : listSumSq (getRowList {i} B0Rows) ≤ {b_row_sqs[i]} := by decide")
    lines.append("private theorem b0_row_bound (i : Fin 51) : listSumSq (getRowList i.1 B0Rows) ≤ lookupRow i.1 b0RowBounds := by")
    lines.append("  fin_cases i")
    for i in range(51):
        lines.append(f"  · exact b0_row_{i}")

    lines.append(f"""
theorem frobSq_B0_le : frobSq B0Mat ≤ (21 / 2 : ℝ) ^ 2 := by
  have hrow : ∀ i : Fin 51, ∑ r : Fin 54, B0Mat i r ^ 2 ≤ ((lookupRow i.1 b0RowBounds : ℝ) / 1000 ^ 2) := by
    intro i
    have hsum := listSumSq_eq_sum_fin 54 (getRowList i.1 B0Rows) (B0Rows_getD_len i)
    have hle : (listSumSq (getRowList i.1 B0Rows) : ℝ) ≤ (lookupRow i.1 b0RowBounds : ℝ) := by
      exact_mod_cast b0_row_bound i
    calc ∑ r : Fin 54, B0Mat i r ^ 2
        = (∑ r : Fin 54, (B0Int i r : ℝ) ^ 2) / 1000 ^ 2 := by
            simp only [B0Mat, Matrix.of_apply, div_pow, ← Finset.sum_div]
      _ = (listSumSq (getRowList i.1 B0Rows) : ℝ) / 1000 ^ 2 := by
            simp only [B0Int, hsum]
      _ ≤ (lookupRow i.1 b0RowBounds : ℝ) / 1000 ^ 2 :=
            div_le_div_of_nonneg_right hle (by norm_num)
  have htotal : (∑ i : Fin 51, ((lookupRow i.1 b0RowBounds : Int) : ℝ)) / 1000 ^ 2 ≤ (21 / 2 : ℝ) ^ 2 := by
    have hs : (∑ i : Fin 51, lookupRow i.1 b0RowBounds) = {b_frob_int_sq} := by decide
    have hsR : (∑ i : Fin 51, (lookupRow i.1 b0RowBounds : ℝ)) = ({b_frob_int_sq} : ℝ) := by exact_mod_cast hs
    rw [hsR]
    norm_num
  calc frobSq B0Mat = ∑ i : Fin 51, ∑ r : Fin 54, B0Mat i r ^ 2 := rfl
    _ ≤ ∑ i : Fin 51, (lookupRow i.1 b0RowBounds : ℝ) / 1000 ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin 51, (lookupRow i.1 b0RowBounds : ℝ)) / 1000 ^ 2 := (Finset.sum_div _ _ _).symm
    _ ≤ (21 / 2 : ℝ) ^ 2 := htotal
""")

    # Per-row pure kernel decide checks for ||I - B0 * A0||_F^2 <= (1/20)^2
    ba_row_sqs = []
    for i in range(51):
        row = b0_int[i]
        s_i = 0
        for j in range(51):
            dot = sum(int(row[r]) * v for r, v in a0_cols[j])
            diff = (SA * SB if i == j else 0) - dot
            s_i += diff * diff
        ba_row_sqs.append(s_i)
    assert sum(ba_row_sqs) == ba_err_int_sq
    lines.append(f"private def baRowBounds : List Int := [{', '.join(str(s) for s in ba_row_sqs)}]")
    for i in range(51):
        lines.append(f"private theorem ba_row_{i} : rowResSq {i} (getRowList {i} B0Rows) A0Cols ≤ {ba_row_sqs[i]} := by decide")
    lines.append("private theorem ba_row_bound (i : Fin 51) :")
    lines.append("    rowResSq i.1 (getRowList i.1 B0Rows) A0Cols ≤ lookupRow i.1 baRowBounds := by")
    lines.append("  fin_cases i")
    for i in range(51):
        lines.append(f"  · exact ba_row_{i}")

    lines.append(f"""
theorem frobSq_I_sub_B0A0_le :
    frobSq ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) ≤ (1 / 20 : ℝ) ^ 2 := by
  have hcol_mem : ∀ j : Fin 51, getColList j.1 A0Cols ∈ A0Cols := fun j =>
    getColList_mem j.1 A0Cols (by rw [A0Cols_len]; exact j.2)
  have hrow : ∀ i : Fin 51,
      ∑ j : Fin 51, ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) i j ^ 2 ≤
        ((lookupRow i.1 baRowBounds : Int) : ℝ) / 10000000 ^ 2 := by
    intro i
    have hres := rowResSqAux_eq_sum i (getRowList i.1 B0Rows) 51 0 A0Cols A0Cols_len
    have hle : (rowResSq i.1 (getRowList i.1 B0Rows) A0Cols : ℝ) ≤ (lookupRow i.1 baRowBounds : ℝ) := by
      exact_mod_cast ba_row_bound i
    have hterm : ∀ j : Fin 51,
        ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) i j ^ 2 =
          (((if i.1 = 0 + j.1 then (10000000 : Int) else 0) -
            sparseDot (getRowList i.1 B0Rows) (getColList j.1 A0Cols) : Int) : ℝ) ^ 2 / 10000000 ^ 2 := by
      intro j
      have hdot := sumLookupCol (getRowList i.1 B0Rows) (getColList j.1 A0Cols)
        (A0Cols_keys_lt _ (hcol_mem j)) (A0Cols_nodup _ (hcol_mem j))
      have hmul : (B0Mat * A0Mat) i j = (sparseDot (getRowList i.1 B0Rows) (getColList j.1 A0Cols) : ℝ) / 10000000 := by
        simp only [Matrix.mul_apply, B0Mat, A0Mat]
        calc ∑ r : Fin 54, ((B0Int i r : ℝ) / 1000) * ((A0Int r j : ℝ) / 10000)
            = (∑ r : Fin 54, (B0Int i r : ℝ) * (A0Int r j : ℝ)) / 10000000 := by
                simp only [div_mul_div_comm, ← Finset.sum_div]; norm_num
          _ = (sparseDot (getRowList i.1 B0Rows) (getColList j.1 A0Cols) : ℝ) / 10000000 := by
                simp only [B0Int, A0Int, hdot]
      have h1 : ((1 : Matrix (Fin 51) (Fin 51) ℝ) i j) =
          ((if i.1 = 0 + j.1 then (10000000 : Int) else 0 : Int) : ℝ) / 10000000 := by
        simp only [Matrix.one_apply, zero_add]
        by_cases hij : i = j
        · subst hij; simp
        · have hv : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          simp [hij, hv]
      rw [Matrix.sub_apply, h1, hmul, ← sub_div, div_pow]
      simp [Int.cast_sub, Int.cast_ite]
    calc ∑ j : Fin 51, ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) i j ^ 2
        = (∑ j : Fin 51, (((if i.1 = 0 + j.1 then (10000000 : Int) else 0) -
            sparseDot (getRowList i.1 B0Rows) (getColList j.1 A0Cols) : Int) : ℝ) ^ 2) / 10000000 ^ 2 := by
            simp_rw [hterm, ← Finset.sum_div]
      _ = (rowResSq i.1 (getRowList i.1 B0Rows) A0Cols : ℝ) / 10000000 ^ 2 := by
            rw [← hres]; rfl
      _ ≤ (lookupRow i.1 baRowBounds : ℝ) / 10000000 ^ 2 :=
            div_le_div_of_nonneg_right hle (by norm_num)
  have htotal : (∑ i : Fin 51, (lookupRow i.1 baRowBounds : ℝ)) / 10000000 ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
    have hs : (∑ i : Fin 51, lookupRow i.1 baRowBounds) = {ba_err_int_sq} := by decide
    have hsR : (∑ i : Fin 51, (lookupRow i.1 baRowBounds : ℝ)) = ({ba_err_int_sq} : ℝ) := by exact_mod_cast hs
    rw [hsR]
    norm_num
  calc frobSq ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat)
      = ∑ i : Fin 51, ∑ j : Fin 51, ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) i j ^ 2 := rfl
    _ ≤ ∑ i : Fin 51, (lookupRow i.1 baRowBounds : ℝ) / 10000000 ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin 51, (lookupRow i.1 baRowBounds : ℝ)) / 10000000 ^ 2 := (Finset.sum_div _ _ _).symm
    _ ≤ (1 / 20 : ℝ) ^ 2 := htotal
""")

    # Exact stacked matrix A_danzer, atom-table perturbation bound, and spectral bound
    lines.append("""/-! ## Stacked operator `A_danzer`, 61-atom quantization perturbation, and spectral bound -/

def idx51Equiv : Fin 17 × Fin 3 ≃ Fin 51 where
  toFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  invFun c := (⟨c.1 / 3, by omega⟩, ⟨c.1 % 3, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv c := by ext; dsimp; omega

def packVec (v : Fin 17 → E3) (c : Fin 51) : ℝ :=
  v (idx51Equiv.symm c).1 (idx51Equiv.symm c).2

theorem vecL2_packVec (v : Fin 17 → E3) : vecL2 (packVec v) = l2Norm v := by
  have hsq : ∑ c : Fin 51, packVec v c ^ 2 = l2NormSq v := by
    rw [← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sq_E3_eq, Fin.sum_univ_three]
    simp [packVec]
  simp [vecL2, l2Norm, hsq]

def danzerEdgesVec (r : Fin 34) : Fin 17 × Fin 17 :=
  danzerContactPairs.get ⟨r.1, by simp [danzerContactPairs]⟩

private theorem danzerEdgesVec_map :
    (List.finRange 34).map danzerEdgesVec = danzerContactPairs := by
  decide

theorem danzerEdgesVec_equiv (f : Fin 17 × Fin 17 → ℝ) :
    (∑ r : Fin 34, f (danzerEdgesVec r)) = ∑ e ∈ danzerEdgesFinset, f e := by
  have hnd : danzerContactPairs.Nodup := by decide
  have hsum : (∑ r : Fin 34, f (danzerEdgesVec r)) =
      ((List.finRange 34).map fun r => f (danzerEdgesVec r)).sum := by
    change (Finset.univ.val.map fun r : Fin 34 => f (danzerEdgesVec r)).sum = _
    rw [Fin.univ_def]
    rfl
  rw [hsum, show (fun r : Fin 34 => f (danzerEdgesVec r)) = f ∘ danzerEdgesVec from rfl,
    ← List.map_map, danzerEdgesVec_map, danzerEdgesFinset, List.sum_toFinset _ hnd]

def A_danzer : Matrix (Fin 54) (Fin 51) ℝ := Matrix.of fun r c =>
  let i : Fin 17 := ⟨c.1 / 3, by omega⟩
  let a : Fin 3 := ⟨c.1 % 3, by omega⟩
  if hr34 : r.1 < 34 then
    let e := danzerEdgesVec ⟨r.1, hr34⟩
    (if i = e.1 then X_D e.2 a else 0) + (if i = e.2 then X_D e.1 a else 0)
  else if hr51 : r.1 < 51 then
    if i = ⟨r.1 - 34, by omega⟩ then 2 * X_D i a else 0
  else if r.1 = 51 then
    match c.1 % 3 with
    | 0 => 0
    | 1 => -(X_D i 2)
    | _ => X_D i 1
  else if r.1 = 52 then
    match c.1 % 3 with
    | 0 => X_D i 2
    | 1 => 0
    | _ => -(X_D i 0)
  else
    match c.1 % 3 with
    | 0 => -(X_D i 1)
    | 1 => X_D i 0
    | _ => 0

private def atomBase (k : Fin 15) : ℝ :=
  match k.1 with
  | 0 => 1
  | 1 => uD
  | 2 => zC uD
  | 3 => zD uD
  | 4 => zE uD
  | 5 => zF uD
  | 6 => zG uD
  | 7 => sx uD
  | 8 => sy uD
  | 9 => rxB uD * sx uD
  | 10 => ryB uD * sy uD
  | 11 => rxE uD * sx uD
  | 12 => ryE uD * sy uD
  | 13 => rxF uD * sx uD
  | _ => ryG uD * sy uD

private def atomVal (t : Fin 61) : ℝ :=
  if h0 : t.1 = 0 then 0
  else
    let k : Fin 15 := ⟨(t.1 - 1) / 4, by omega⟩
    let m : Nat := (t.1 - 1) % 4
    match m with
    | 0 => atomBase k
    | 1 => -(atomBase k)
    | 2 => 2 * atomBase k
    | _ => -(2 * atomBase k)

private def atomIntList : List Int := [
  """)
    lines.append("  " + ", ".join(str(x) for x in atom_int))
    lines.append("""]

private def atomInt (t : Fin 61) : Int :=
  lookupRow t.1 atomIntList

private def negAtom (t : Fin 61) : Fin 61 :=
  if h0 : t.1 = 0 then 0
  else
    let q := (t.1 - 1) / 4
    let m := (t.1 - 1) % 4
    match m with
    | 0 => ⟨4 * q + 2, by omega⟩
    | 1 => ⟨4 * q + 1, by omega⟩
    | 2 => ⟨4 * q + 4, by omega⟩
    | _ => ⟨4 * q + 3, by omega⟩

private def twoAtom (t : Fin 61) : Fin 61 :=
  if h0 : t.1 = 0 then 0
  else
    let q := (t.1 - 1) / 4
    let m := (t.1 - 1) % 4
    match m with
    | 0 => ⟨4 * q + 3, by omega⟩
    | 1 => ⟨4 * q + 4, by omega⟩
    | 2 => ⟨4 * q + 3, by omega⟩
    | _ => ⟨4 * q + 4, by omega⟩

private theorem atomVal_zero : atomVal 0 = 0 := by simp [atomVal]
private theorem atomInt_zero : atomInt 0 = 0 := by decide

private theorem atomVal_neg (t : Fin 61) : atomVal (negAtom t) = -atomVal t := by
  fin_cases t <;> simp [atomVal, negAtom]
""")
    lines.append("""private def is1xAtom (t : Fin 61) : Bool :=
  t.1 == 0 || ((t.1 - 1) % 4 < 2)

private theorem atomVal_two (t : Fin 61) (ht : is1xAtom t = true) :
    atomVal (twoAtom t) = 2 * atomVal t := by
  fin_cases t <;> simp [is1xAtom, atomVal, twoAtom] at ht ⊢

private def xdAtom (i : Fin 17) (a : Fin 3) : Fin 61 :=
  match i.1, a.1 with
  | 0, 2 => 1
  | 1, 0 => 37 | 1, 1 => 41 | 1, 2 => 5
  | 2, 0 => 37 | 2, 1 => 42 | 2, 2 => 5
  | 3, 0 => 38 | 3, 1 => 41 | 3, 2 => 5
  | 4, 0 => 38 | 4, 1 => 42 | 4, 2 => 5
  | 5, 0 => 29 | 5, 2 => 9
  | 6, 0 => 30 | 6, 2 => 9
  | 7, 1 => 33 | 7, 2 => 13
  | 8, 1 => 34 | 8, 2 => 13
  | 9, 0 => 45 | 9, 1 => 49 | 9, 2 => 17
  | 10, 0 => 45 | 10, 1 => 50 | 10, 2 => 17
  | 11, 0 => 46 | 11, 1 => 49 | 11, 2 => 17
  | 12, 0 => 46 | 12, 1 => 50 | 12, 2 => 17
  | 13, 0 => 53 | 13, 2 => 21
  | 14, 0 => 54 | 14, 2 => 21
  | 15, 1 => 57 | 15, 2 => 25
  | 16, 1 => 58 | 16, 2 => 25
  | _, _ => 0

private theorem xdAtom_is1x (i : Fin 17) (a : Fin 3) : is1xAtom (xdAtom i a) = true := by
  revert i a
  decide

private theorem X_D_eq_atomVal (i : Fin 17) (a : Fin 3) :
    X_D i a = atomVal (xdAtom i a) := by
  fin_cases i <;> fin_cases a <;>
    simp [X_D, mkVec, xdAtom, atomVal, atomBase, rxC, ryD]

private def aDanzerAtom (r : Fin 54) (c : Fin 51) : Fin 61 :=
  let i : Fin 17 := ⟨c.1 / 3, by omega⟩
  let a : Fin 3 := ⟨c.1 % 3, by omega⟩
  if hr34 : r.1 < 34 then
    let e := danzerEdgesVec ⟨r.1, hr34⟩
    if i == e.1 then xdAtom e.2 a
    else if i == e.2 then xdAtom e.1 a
    else 0
  else if hr51 : r.1 < 51 then
    if i == ⟨r.1 - 34, by omega⟩ then twoAtom (xdAtom i a) else 0
  else if r.1 = 51 then
    match c.1 % 3 with
    | 0 => 0
    | 1 => negAtom (xdAtom i 2)
    | _ => xdAtom i 1
  else if r.1 = 52 then
    match c.1 % 3 with
    | 0 => xdAtom i 2
    | 1 => 0
    | _ => negAtom (xdAtom i 0)
  else
    match c.1 % 3 with
    | 0 => negAtom (xdAtom i 1)
    | 1 => xdAtom i 0
    | _ => 0

private theorem A_danzer_eq_atomVal (r : Fin 54) (c : Fin 51) :
    A_danzer r c = atomVal (aDanzerAtom r c) := by
  let i : Fin 17 := ⟨c.1 / 3, by omega⟩
  let a : Fin 3 := ⟨c.1 % 3, by omega⟩
  by_cases hr34 : r.1 < 34
  · simp only [A_danzer, aDanzerAtom, Matrix.of_apply, hr34, dite_true]
    let e := danzerEdgesVec ⟨r.1, hr34⟩
    change (if i = e.1 then X_D e.2 a else 0) + (if i = e.2 then X_D e.1 a else 0) =
      atomVal (if i == e.1 then xdAtom e.2 a else if i == e.2 then xdAtom e.1 a else 0)
    have hir : e.1 ≠ e.2 := by
      apply danzerEdgesFinset_irrefl
      have hm : e ∈ danzerContactPairs := List.get_mem _ _
      simpa [danzerEdgesFinset, List.mem_toFinset] using hm
    by_cases h1 : i = e.1
    · simp [h1, hir, X_D_eq_atomVal]
    · by_cases h2 : i = e.2
      · simp [h2, hir.symm, X_D_eq_atomVal]
      · have hb1 : (i == e.1) = false := beq_false_of_ne h1
        have hb2 : (i == e.2) = false := beq_false_of_ne h2
        simp [h1, h2, hb1, hb2, atomVal_zero]
  · by_cases hr51 : r.1 < 51
    · simp only [A_danzer, aDanzerAtom, Matrix.of_apply, hr34, dite_false, hr51, dite_true]
      let i : Fin 17 := ⟨c.1 / 3, by omega⟩
      let a : Fin 3 := ⟨c.1 % 3, by omega⟩
      change (if i = ⟨r.1 - 34, by omega⟩ then 2 * X_D i a else 0) =
        atomVal (if i == ⟨r.1 - 34, by omega⟩ then twoAtom (xdAtom i a) else 0)
      by_cases hi : i = ⟨r.1 - 34, by omega⟩
      · simp [hi, X_D_eq_atomVal, atomVal_two _ (xdAtom_is1x _ _)]
      · have hbi : (i == ⟨r.1 - 34, by omega⟩) = false := beq_false_of_ne hi
        simp [hi, hbi, atomVal_zero]
    · by_cases h51 : r.1 = 51
      · rw [show r = (51 : Fin 54) from Fin.ext (by simp [h51])]
        rcases (by omega : c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2) with h | h | h <;>
          simp [A_danzer, aDanzerAtom, Matrix.of_apply, h, atomVal_zero, atomVal_neg, X_D_eq_atomVal]
      · by_cases h52 : r.1 = 52
        · rw [show r = (52 : Fin 54) from Fin.ext (by simp [h52])]
          rcases (by omega : c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2) with h | h | h <;>
            simp [A_danzer, aDanzerAtom, Matrix.of_apply, h, atomVal_zero, atomVal_neg, X_D_eq_atomVal]
        · have hr53 : r.1 = 53 := by omega
          rw [show r = (53 : Fin 54) from Fin.ext (by simp [hr53])]
          rcases (by omega : c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2) with h | h | h <;>
            simp [A_danzer, aDanzerAtom, Matrix.of_apply, h, atomVal_zero, atomVal_neg, X_D_eq_atomVal]
""")

    # Per-column pure-kernel decide check matching A0Int with atomInt o aDanzerAtom
    lines.append("-- Per-column pure-kernel decide verification that A0Int matches atomInt (aDanzerAtom)")
    for c in range(51):
        lines.append(
            f"private theorem a0_col_{c} : ∀ r : Fin 54, A0Int r {c} = atomInt (aDanzerAtom r {c}) := by decide"
        )
    lines.append("private theorem A0Int_eq_atomInt (r : Fin 54) (c : Fin 51) :")
    lines.append("    A0Int r c = atomInt (aDanzerAtom r c) := by")
    lines.append("  fin_cases c")
    for c in range(51):
        lines.append(f"  · exact a0_col_{c} r")

    # Atom bounds (30 cases via abs_neg symmetry)
    lines.append("\nprivate theorem atomVal_err_base (k : Fin 15) :")
    lines.append("    |atomBase k - (atomInt ⟨4 * k.1 + 1, by omega⟩ : ℝ) / 10000| ≤ 1 / 10000 ∧")
    lines.append("    |2 * atomBase k - (atomInt ⟨4 * k.1 + 3, by omega⟩ : ℝ) / 10000| ≤ 1 / 10000 := by")
    lines.append("  fin_cases k")
    for k, (name, _) in enumerate(BASE_ORDER):
        ht = base_thm[name]
        v1 = atom_int[4 * k + 1]
        v2 = atom_int[4 * k + 3]
        lines.append("  · constructor")
        lines.append("    · have hi : (atomInt ⟨4 * " + str(k) + " + 1, by omega⟩ : ℝ) = (" + str(v1) + " : ℝ) := by")
        lines.append("        exact_mod_cast (by decide : atomInt ⟨4 * " + str(k) + " + 1, by omega⟩ = " + str(v1) + ")")
        lines.append(f"      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [{ht}]")
        lines.append("    · have hi : (atomInt ⟨4 * " + str(k) + " + 3, by omega⟩ : ℝ) = (" + str(v2) + " : ℝ) := by")
        lines.append("        exact_mod_cast (by decide : atomInt ⟨4 * " + str(k) + " + 3, by omega⟩ = " + str(v2) + ")")
        lines.append(f"      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [{ht}]")

    lines.append("""
private theorem atomInt_neg_symm (k : Fin 15) :
    atomInt ⟨4 * k.1 + 2, by omega⟩ = -atomInt ⟨4 * k.1 + 1, by omega⟩ ∧
    atomInt ⟨4 * k.1 + 4, by omega⟩ = -atomInt ⟨4 * k.1 + 3, by omega⟩ := by
  revert k
  decide

private theorem atomVal_err (t : Fin 61) :
    |atomVal t - (atomInt t : ℝ) / 10000| ≤ 1 / 10000 := by
  by_cases h0 : t.1 = 0
  · have ht0 : t = 0 := Fin.ext h0
    subst ht0
    simp [atomVal_zero, atomInt_zero]
  · let k : Fin 15 := ⟨(t.1 - 1) / 4, by omega⟩
    have hbase := atomVal_err_base k
    have hsym := atomInt_neg_symm k
    have hsym1 : (atomInt ⟨4 * k.1 + 2, by omega⟩ : ℝ) = -(atomInt ⟨4 * k.1 + 1, by omega⟩ : ℝ) := by
      exact_mod_cast hsym.1
    have hsym2 : (atomInt ⟨4 * k.1 + 4, by omega⟩ : ℝ) = -(atomInt ⟨4 * k.1 + 3, by omega⟩ : ℝ) := by
      exact_mod_cast hsym.2
    have hm : (t.1 - 1) % 4 = 0 ∨ (t.1 - 1) % 4 = 1 ∨ (t.1 - 1) % 4 = 2 ∨ (t.1 - 1) % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · have ht : t.1 = 4 * k.1 + 1 := by simp [k]; omega
      have h1 : t = ⟨4 * k.1 + 1, by omega⟩ := Fin.ext ht
      have hval : atomVal t = atomBase k := by simp [atomVal, h0, k, h]
      rw [hval, h1]
      exact hbase.1
    · have ht : t.1 = 4 * k.1 + 2 := by simp [k]; omega
      have h2 : t = ⟨4 * k.1 + 2, by omega⟩ := Fin.ext ht
      have hval : atomVal t = -atomBase k := by simp [atomVal, h0, k, h]
      rw [hval, h2, hsym1]
      have heq : -atomBase k - (-(atomInt ⟨4 * k.1 + 1, by omega⟩ : ℝ)) / 10000 =
          -(atomBase k - (atomInt ⟨4 * k.1 + 1, by omega⟩ : ℝ) / 10000) := by ring
      rw [heq, abs_neg]
      exact hbase.1
    · have ht : t.1 = 4 * k.1 + 3 := by simp [k]; omega
      have h3 : t = ⟨4 * k.1 + 3, by omega⟩ := Fin.ext ht
      have hval : atomVal t = 2 * atomBase k := by simp [atomVal, h0, k, h]
      rw [hval, h3]
      exact hbase.2
    · have ht : t.1 = 4 * k.1 + 4 := by simp [k]; omega
      have h4 : t = ⟨4 * k.1 + 4, by omega⟩ := Fin.ext ht
      have hval : atomVal t = -(2 * atomBase k) := by simp [atomVal, h0, k, h]
      rw [hval, h4, hsym2]
      have heq : -(2 * atomBase k) - (-(atomInt ⟨4 * k.1 + 3, by omega⟩ : ℝ)) / 10000 =
          -(2 * atomBase k - (atomInt ⟨4 * k.1 + 3, by omega⟩ : ℝ) / 10000) := by ring
      rw [heq, abs_neg]
      exact hbase.2
""")

    for c in range(51):
        lines.append(
            f"private theorem nz_col_{c} : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r {c} ≠ 0).card ≤ 8 := by decide"
        )
    lines.append("private theorem aDanzerAtom_nonzero_col (c : Fin 51) :")
    lines.append("    (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r c ≠ 0).card ≤ 8 := by")
    lines.append("  fin_cases c")
    for c in range(51):
        lines.append(f"  · exact nz_col_{c}")

    lines.append("""
private theorem aDanzerAtom_nonzero_card :
    (Finset.univ.filter fun p : Fin 54 × Fin 51 => aDanzerAtom p.1 p.2 ≠ 0).card ≤ 408 := by
  have hpart :
      (Finset.univ.filter fun p : Fin 54 × Fin 51 => aDanzerAtom p.1 p.2 ≠ 0).card =
        ∑ c : Fin 51, (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r c ≠ 0).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hpart]
  calc ∑ c : Fin 51, (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r c ≠ 0).card
      ≤ ∑ _c : Fin 51, 8 := Finset.sum_le_sum fun c _ => aDanzerAtom_nonzero_col c
    _ = 408 := by norm_num

theorem frobSq_A_sub_A0_le : frobSq (A_danzer - A0Mat) ≤ (1 / 200 : ℝ) ^ 2 := by
  have hterm : ∀ r : Fin 54, ∀ c : Fin 51,
      (A_danzer r c - A0Mat r c) ^ 2 ≤ if aDanzerAtom r c = 0 then 0 else (1 / 10000 : ℝ) ^ 2 := by
    intro r c
    simp only [A_danzer_eq_atomVal, A0Mat, Matrix.of_apply, A0Int_eq_atomInt]
    split_ifs with h0
    · simp [h0, atomVal_zero, atomInt_zero]
    · have herr := atomVal_err (aDanzerAtom r c)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) herr 2
  have hsum : frobSq (A_danzer - A0Mat) ≤
      ∑ p : Fin 54 × Fin 51, if aDanzerAtom p.1 p.2 = 0 then (0 : ℝ) else (1 / 10000 : ℝ) ^ 2 := by
    have hf : (∑ i : Fin 54, ∑ j : Fin 51, (A_danzer - A0Mat) i j ^ 2) =
        ∑ p : Fin 54 × Fin 51, (A_danzer - A0Mat) p.1 p.2 ^ 2 :=
      (Fintype.sum_prod_type (fun p : Fin 54 × Fin 51 => (A_danzer - A0Mat) p.1 p.2 ^ 2)).symm
    rw [frobSq, hf]
    exact Finset.sum_le_sum fun p _ => hterm p.1 p.2
  have hnz : (∑ p : Fin 54 × Fin 51, if aDanzerAtom p.1 p.2 = 0 then (0 : ℝ) else (1 / 10000 : ℝ) ^ 2) =
      ((Finset.univ.filter fun p : Fin 54 × Fin 51 => aDanzerAtom p.1 p.2 ≠ 0).card : ℝ) * (1 / 10000 : ℝ) ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h0 : aDanzerAtom p.1 p.2 = 0 <;> simp [h0]
  have hcard : ((Finset.univ.filter fun p : Fin 54 × Fin 51 => aDanzerAtom p.1 p.2 ≠ 0).card : ℝ) ≤ 408 := by
    exact_mod_cast aDanzerAtom_nonzero_card
  have h408 : (408 : ℝ) * (1 / 10000 : ℝ) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by norm_num
  exact hsum.trans (le_trans (le_of_eq hnz) (le_trans (mul_le_mul_of_nonneg_right hcard (by norm_num)) h408))

private theorem E3_sum_apply {α : Type*} (s : Finset α) (f : α → E3) (k : Fin 3) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem A_danzer_mulVec_packVec (v : Fin 17 → E3)
    (hv_perp : ∀ i, ⟪v i, X_D i⟫ = 0) (hv_slice : v ∈ orthSlice X_D) :
    vecL2 (A_danzer.mulVec (packVec v)) =
      Real.sqrt (∑ e ∈ danzerEdgesFinset, sphRigidityRate X_D v e ^ 2) := by
  have hrow34 : ∀ r : Fin 34,
      (A_danzer.mulVec (packVec v) ⟨r.1, by omega⟩) =
        sphRigidityRate X_D v (danzerEdgesVec r) := by
    intro r
    let e := danzerEdgesVec r
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨r.1, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, ∑ a : Fin 3,
          ((if p = e.1 then X_D e.2 a else 0) + (if p = e.2 then X_D e.1 a else 0)) * v p a := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
      have hp : (⟨(idx51Equiv (p, a)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have ha : (⟨(idx51Equiv (p, a)).1 % 3, by omega⟩ : Fin 3) = a := by
        ext; dsimp [idx51Equiv]; omega
      simp [A_danzer, r.2, hp, ha, packVec, e]
    rw [hsimp]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hsum1 : (∑ p : Fin 17, ∑ a : Fin 3, (if p = e.1 then X_D e.2 a else 0) * v p a) =
        ⟪X_D e.2, v e.1⟫ := by
      have hi : ∀ p : Fin 17, (∑ a : Fin 3, (if p = e.1 then X_D e.2 a else 0) * v p a) =
          if p = e.1 then ⟪X_D e.2, v e.1⟫ else 0 := fun p => by
        by_cases hp : p = e.1
        · subst hp; simp [inner_E3_eq, Fin.sum_univ_three]
        · simp [hp]
      simp_rw [hi]
      simp
    have hsum2 : (∑ p : Fin 17, ∑ a : Fin 3, (if p = e.2 then X_D e.1 a else 0) * v p a) =
        ⟪X_D e.1, v e.2⟫ := by
      have hj : ∀ p : Fin 17, (∑ a : Fin 3, (if p = e.2 then X_D e.1 a else 0) * v p a) =
          if p = e.2 then ⟪X_D e.1, v e.2⟫ else 0 := fun p => by
        by_cases hp : p = e.2
        · subst hp; simp [inner_E3_eq, Fin.sum_univ_three]
        · simp [hp]
      simp_rw [hj]
      simp
    rw [hsum1, hsum2, real_inner_comm (v e.1) (X_D e.2), sphRigidityRate]
    ring
  have hrow51 : ∀ i : Fin 17,
      A_danzer.mulVec (packVec v) ⟨34 + i.1, by omega⟩ = 0 := by
    intro i
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨34 + i.1, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, ∑ a : Fin 3,
          (if p = i then 2 * X_D p a else 0) * v p a := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
      have hpNat : (idx51Equiv (p, a)).1 / 3 = p.1 := by dsimp [idx51Equiv]; omega
      have ha : (⟨(idx51Equiv (p, a)).1 % 3, by omega⟩ : Fin 3) = a := by
        ext; dsimp [idx51Equiv]; omega
      have hrnot34 : ¬ (34 + i.1 < 34) := by omega
      have hr51 : 34 + i.1 < 51 := by omega
      simp [A_danzer, Matrix.of_apply, hrnot34, hr51, hpNat, ha, packVec, Fin.val_inj]
    rw [hsimp]
    have hp0 : ∀ p : Fin 17, (∑ a : Fin 3, (if p = i then 2 * X_D p a else 0) * v p a) =
        if p = i then 2 * ⟪v i, X_D i⟫ else 0 := fun p => by
      by_cases hp : p = i
      · subst hp; simp [inner_E3_eq, Fin.sum_univ_three]; ring
      · simp [hp]
    simp_rw [hp0, hv_perp i, mul_zero, ite_self, Finset.sum_const_zero]
  have hslice_eq : (∑ i : Fin 17, cross3 (X_D i) (v i)) = 0 := hv_slice
  have hk_zero : ∀ k : Fin 3, (∑ i : Fin 17, cross3 (X_D i) (v i) k) = 0 := fun k => by
    have hk := congrArg (fun x : E3 => x k) hslice_eq
    rw [E3_sum_apply] at hk
    simpa using hk
  have hrow_51 : A_danzer.mulVec (packVec v) ⟨51, by omega⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨51, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, cross3 (X_D p) (v p) 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_three]
      have hmod0 : (idx51Equiv (p, 0)).1 % 3 = 0 := by dsimp [idx51Equiv]; omega
      have hmod1 : (idx51Equiv (p, 1)).1 % 3 = 1 := by dsimp [idx51Equiv]; omega
      have hmod2 : (idx51Equiv (p, 2)).1 % 3 = 2 := by dsimp [idx51Equiv]; omega
      have hdiv1 : (⟨(idx51Equiv (p, 1)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hdiv2 : (⟨(idx51Equiv (p, 2)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hpa0 : (idx51Equiv.symm (idx51Equiv (p, 0))) = (p, 0) := idx51Equiv.left_inv _
      have hpa1 : (idx51Equiv.symm (idx51Equiv (p, 1))) = (p, 1) := idx51Equiv.left_inv _
      have hpa2 : (idx51Equiv.symm (idx51Equiv (p, 2))) = (p, 2) := idx51Equiv.left_inv _
      simp [A_danzer, Matrix.of_apply, packVec, hmod0, hmod1, hmod2, hdiv1, hdiv2,
        hpa0, hpa1, hpa2, cross3]
      ring
    rw [hsimp]
    exact hk_zero 0
  have hrow_52 : A_danzer.mulVec (packVec v) ⟨52, by omega⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨52, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, cross3 (X_D p) (v p) 1 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_three]
      have hmod0 : (idx51Equiv (p, 0)).1 % 3 = 0 := by dsimp [idx51Equiv]; omega
      have hmod1 : (idx51Equiv (p, 1)).1 % 3 = 1 := by dsimp [idx51Equiv]; omega
      have hmod2 : (idx51Equiv (p, 2)).1 % 3 = 2 := by dsimp [idx51Equiv]; omega
      have hdiv0 : (⟨(idx51Equiv (p, 0)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hdiv2 : (⟨(idx51Equiv (p, 2)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hpa0 : (idx51Equiv.symm (idx51Equiv (p, 0))) = (p, 0) := idx51Equiv.left_inv _
      have hpa1 : (idx51Equiv.symm (idx51Equiv (p, 1))) = (p, 1) := idx51Equiv.left_inv _
      have hpa2 : (idx51Equiv.symm (idx51Equiv (p, 2))) = (p, 2) := idx51Equiv.left_inv _
      simp [A_danzer, Matrix.of_apply, packVec, hmod0, hmod1, hmod2, hdiv0, hdiv2,
        hpa0, hpa1, hpa2, cross3]
      ring
    rw [hsimp]
    exact hk_zero 1
  have hrow_53 : A_danzer.mulVec (packVec v) ⟨53, by omega⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨53, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, cross3 (X_D p) (v p) 2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_three]
      have hmod0 : (idx51Equiv (p, 0)).1 % 3 = 0 := by dsimp [idx51Equiv]; omega
      have hmod1 : (idx51Equiv (p, 1)).1 % 3 = 1 := by dsimp [idx51Equiv]; omega
      have hmod2 : (idx51Equiv (p, 2)).1 % 3 = 2 := by dsimp [idx51Equiv]; omega
      have hdiv0 : (⟨(idx51Equiv (p, 0)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hdiv1 : (⟨(idx51Equiv (p, 1)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hpa0 : (idx51Equiv.symm (idx51Equiv (p, 0))) = (p, 0) := idx51Equiv.left_inv _
      have hpa1 : (idx51Equiv.symm (idx51Equiv (p, 1))) = (p, 1) := idx51Equiv.left_inv _
      have hpa2 : (idx51Equiv.symm (idx51Equiv (p, 2))) = (p, 2) := idx51Equiv.left_inv _
      simp [A_danzer, Matrix.of_apply, packVec, hmod0, hmod1, hmod2, hdiv0, hdiv1,
        hpa0, hpa1, hpa2, cross3]
      ring
    rw [hsimp]
    exact hk_zero 2
  have hsum54 : (∑ r : Fin 54, A_danzer.mulVec (packVec v) r ^ 2) =
      ∑ e ∈ danzerEdgesFinset, sphRigidityRate X_D v e ^ 2 := by
    have hsplit54 : ∀ f : Fin 54 → ℝ, (∑ r : Fin 54, f r) =
        (∑ r : Fin 34, f ⟨r.1, by omega⟩) + (∑ i : Fin 17, f ⟨34 + i.1, by omega⟩) +
          (f ⟨51, by omega⟩ + f ⟨52, by omega⟩ + f ⟨53, by omega⟩) := by
      intro f
      let e54 : (Fin 34 ⊕ Fin 17) ⊕ Fin 3 ≃ Fin 54 :=
        { toFun := fun x => match x with
            | Sum.inl (Sum.inl r) => ⟨r.1, by omega⟩
            | Sum.inl (Sum.inr i) => ⟨34 + i.1, by omega⟩
            | Sum.inr k => ⟨51 + k.1, by omega⟩
          invFun := fun r =>
            if hr34 : r.1 < 34 then Sum.inl (Sum.inl ⟨r.1, hr34⟩)
            else if hr51 : r.1 < 51 then Sum.inl (Sum.inr ⟨r.1 - 34, by omega⟩)
            else Sum.inr ⟨r.1 - 51, by omega⟩
          left_inv := fun x => by
            rcases x with (r | i) | k
            · simp
            · simp [show ¬(34 + i.1 < 34) by omega, show 34 + i.1 < 51 by omega]
            · simp [show ¬(51 + k.1 < 34) by omega, show ¬(51 + k.1 < 51) by omega]
          right_inv := fun r => by
            ext
            by_cases h1 : r.1 < 34
            · simp [h1]
            · by_cases h2 : r.1 < 51
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega }
      rw [← Equiv.sum_comp e54, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three]
      simp [e54]
    rw [hsplit54]
    simp only [hrow34, hrow51, hrow_51, hrow_52, hrow_53, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
    exact danzerEdgesVec_equiv (fun e => sphRigidityRate X_D v e ^ 2)
  rw [vecL2, hsum54]

theorem danzer17_spectral_lower_bound (v : Fin 17 → E3)
    (hv_perp : ∀ i, ⟪v i, X_D i⟫ = 0) (hv_slice : v ∈ orthSlice X_D) :
    cHat * l2Norm v ≤ Real.sqrt (∑ e ∈ danzerEdgesFinset, sphRigidityRate X_D v e ^ 2) := by
  have hspec := left_inverse_spectral_bound (δB := (21 / 2 : ℝ)) (δBA := (1 / 20 : ℝ))
    (δA := (1 / 200 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    frobSq_B0_le frobSq_I_sub_B0A0_le frobSq_A_sub_A0_le (by norm_num) (packVec v)
  have hc_le : cHat ≤ (1 - ((1 / 20 : ℝ) + (21 / 2 : ℝ) * (1 / 200 : ℝ))) / (21 / 2 : ℝ) := by
    norm_num [cHat]
  have h1 : cHat * l2Norm v ≤
      ((1 - ((1 / 20 : ℝ) + (21 / 2 : ℝ) * (1 / 200 : ℝ))) / (21 / 2 : ℝ)) * vecL2 (packVec v) := by
    rw [vecL2_packVec v]
    exact mul_le_mul_of_nonneg_right hc_le (l2Norm_nonneg v)
  have h2 := h1.trans hspec
  rwa [A_danzer_mulVec_packVec v hv_perp hv_slice] at h2

theorem kappaDanzer_le :
    kappaDanzer ≤ (wMinHat * cHat / Real.sqrt (danzerEdgesFinset.card : ℝ) - etaHat) / (1 - wMinHat) := by
  have hsq : Real.sqrt (danzerEdgesFinset.card : ℝ) ≤ 6 := by
    rw [danzerEdgesFinset_card, Real.sqrt_le_iff]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt (danzerEdgesFinset.card : ℝ) := by
    rw [danzerEdgesFinset_card]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hfrac : wMinHat * cHat / 6 ≤ wMinHat * cHat / Real.sqrt (danzerEdgesFinset.card : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num [wMinHat, cHat]) hsqrt_pos hsq
  have hlin : kappaDanzer ≤ (wMinHat * cHat / 6 - etaHat) / (1 - wMinHat) := by
    norm_num [kappaDanzer, wMinHat, cHat, etaHat]
  have hden : 0 < 1 - wMinHat := by norm_num [wMinHat]
  exact hlin.trans (div_le_div_of_nonneg_right (by linarith) hden.le)

end

end TammesContactGraphs.Danzer17
""")

    out_path = Path(__file__).resolve().parent.parent / "TammesContactGraphs" / "Danzer17" / "LocalOptCert.lean"
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} ({len(lines)} lines, {nonzero_count} nonzero A0 entries)")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit-lean", action="store_true")
    args = ap.parse_args()
    res = verify_all_exact(emit_lean=args.emit_lean)
    for k, v in res.items():
        if isinstance(v, Fraction):
            print(f"{k} = {v} ({float(v):.8e})")
        else:
            print(f"{k} = {v}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
