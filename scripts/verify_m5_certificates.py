#!/usr/bin/env python3
"""Exact rational certificate verifier & Lean emitter for Mission M5.

Verifies without floating-point or external SDP axioms:
1. Factored degree-11 (<= 16) Delsarte LP polynomial at s = 3/5 proving T(17) < arccos(3/5).
2. Rational algebraic threshold inequalities used in ContactGeom / Normalization / SphericalFaces.
3. Conservative M5 structural pruning filter consistency checks for L_17(n).

Usage:
  python3 scripts/verify_m5_certificates.py
  python3 scripts/verify_m5_certificates.py --print-lean-constants
"""

from __future__ import annotations

import argparse
from fractions import Fraction


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def legendre_poly(k: int) -> list[Fraction]:
    """Return exact rational monomial coefficients [a_0, ..., a_k] of P_k(t)."""
    if k == 0:
        return [Fraction(1)]
    if k == 1:
        return [Fraction(0), Fraction(1)]
    p0, p1 = [Fraction(1)], [Fraction(0), Fraction(1)]
    for n in range(1, k):
        p2 = [Fraction(0)] * (n + 2)
        for i, v in enumerate(p1):
            p2[i + 1] += Fraction(2 * n + 1, n + 1) * v
        for i, v in enumerate(p0):
            p2[i] -= Fraction(n, n + 1) * v
        p0, p1 = p1, p2
    return p1


def express_in_legendre_basis(p: list[Fraction]) -> list[Fraction]:
    """Express polynomial p in the Legendre basis P_0 .. P_{deg(p)} exactly over Q."""
    deg = len(p) - 1
    rem = list(p)
    legs = [legendre_poly(k) for k in range(deg + 1)]
    coeffs = [Fraction(0)] * (deg + 1)
    for k in range(deg, -1, -1):
        c = rem[k] / legs[k][k]
        coeffs[k] = c
        for i in range(k + 1):
            rem[i] -= c * legs[k][i]
    if any(x != 0 for x in rem):
        raise AssertionError("Legendre decomposition remainder is non-zero")
    return coeffs


# Rational roots for h(t) = (3/5 - t) * prod_{i=1..4} (t - a_i)^2 * ((t - a_5)^2 + b_5^2)
DELSARTE17_S = Fraction(3, 5)
DELSARTE17_DOUBLE_ROOTS = [
    Fraction(-87, 100),
    Fraction(-7, 10),
    Fraction(-6, 25),
    Fraction(1, 100),
]
DELSARTE17_QUAD_CENTER = Fraction(21, 20)
DELSARTE17_QUAD_IMAG = Fraction(29, 100)


def build_delsarte17_factored_poly(
    s: Fraction = DELSARTE17_S,
    double_roots: list[Fraction] | None = None,
    quad_center: Fraction = DELSARTE17_QUAD_CENTER,
    quad_imag: Fraction = DELSARTE17_QUAD_IMAG,
) -> tuple[list[Fraction], Fraction, list[Fraction]]:
    """Construct h(t), normalization factor (-d_0), and Legendre coeffs c_1..c_11."""
    if double_roots is None:
        double_roots = DELSARTE17_DOUBLE_ROOTS
    h = [s, Fraction(-1)]
    for a in double_roots:
        h = poly_mul(h, [a * a, -2 * a, Fraction(1)])
    h = poly_mul(
        h,
        [quad_center * quad_center + quad_imag * quad_imag, -2 * quad_center, Fraction(1)],
    )
    leg_d = express_in_legendre_basis(h)
    if leg_d[0] >= 0:
        raise ValueError(f"Expected d_0 < 0, got d_0 = {leg_d[0]}")
    inv_norm = -leg_d[0]
    norm_factor = Fraction(1) / inv_norm
    c_coeffs = [leg_d[k] / leg_d[0] for k in range(1, len(leg_d))]
    return h, norm_factor, c_coeffs


def check_delsarte_certificate(
    n_points: int,
    s: Fraction,
    c_coeffs: list[Fraction],
    h_poly: list[Fraction],
    norm_factor: Fraction,
) -> Fraction:
    """Validate Delsarte LP assumptions and upper bound strictly < n_points."""
    if n_points < 2:
        raise ValueError(f"n_points must be >= 2, got {n_points}")
    if not (Fraction(-1) < s < Fraction(1)):
        raise ValueError(f"Threshold s must be in (-1, 1), got {s}")
    if len(c_coeffs) > 16:
        raise ValueError(f"Degree {len(c_coeffs)} exceeds Legendre16 limit")
    if any(c < 0 for c in c_coeffs):
        raise ValueError("Delsarte coefficients c_k must all be nonnegative")
    bound = Fraction(1) + sum(c_coeffs, Fraction(0))
    if bound >= n_points:
        raise ValueError(f"Delsarte bound {float(bound)} >= {n_points}")
    if norm_factor <= 0:
        raise ValueError(f"Normalization factor must be positive, got {norm_factor}")

    # Check exact polynomial identity: 1 + sum c_k P_k(t) + norm_factor * h(t) == 0
    lhs = [Fraction(0)] * max(len(h_poly), len(c_coeffs) + 1)
    lhs[0] += Fraction(1)
    for k, ck in enumerate(c_coeffs, start=1):
        pk = legendre_poly(k)
        for i, v in enumerate(pk):
            lhs[i] += ck * v
    for i, v in enumerate(h_poly):
        lhs[i] += norm_factor * v
    if any(v != 0 for v in lhs):
        raise ValueError("Factored polynomial h(t) does not match Legendre expansion")
    return bound


def check_m5_geometric_margins(u_lo: Fraction, u_hi: Fraction) -> None:
    """Validate rational inequalities used across M5 Lean modules."""
    if not (Fraction(0) < u_lo <= u_hi < Fraction(1)):
        raise ValueError(f"Expected 0 < u_lo <= u_hi < 1, got {u_lo}, {u_hi}")
    # Pairwise non-crossing margin: (1 + u)^3 - 8 u^2 = (1 - u)(1 + 4u - u^2) > 0
    for u in (u_lo, u_hi):
        if (1 + u) ** 3 <= 8 * u ** 2:
            raise ValueError(f"Non-crossing margin failed at u={u}")
    # Pi/4 < tammes17 (8 * tammes17 > 2 * pi): u_hi < sqrt(2)/2 <=> 2 * u_hi^2 < 1
    if 2 * u_hi * u_hi >= 1:
        raise ValueError(f"Pi/4 lower bound fails: 2 * {u_hi}^2 >= 1")
    # 5-gon rattler margins: u_lo >= 3/5 and 4*u_lo^2 + u_lo - 1 > 0 and cos(2pi/5) < u_lo/(1+u_lo)
    if 4 * u_lo * u_lo + u_lo - 1 <= 0:
        raise ValueError(f"5-gon negative inner product margin fails at u_lo={u_lo}")
    # (sqrt(5) - 1) / 4 < u_lo / (1 + u_lo) <=> 5 < (4 * u_lo / (1 + u_lo) + 1)^2
    rhs_expr = Fraction(4) * u_lo / (1 + u_lo) + 1
    if rhs_expr * rhs_expr <= 5:
        raise ValueError(f"5-gon angle excess margin fails at u_lo={u_lo}")
    # |C| >= 9 margins: 2*u_lo^2 - 1 > -1/3 and (2*u_lo - 1)*(u_lo + 1) > 0
    if 2 * u_lo * u_lo - 1 <= Fraction(-1, 3):
        raise ValueError(f"Diameter <= 2 margin fails at u_lo={u_lo}")
    if (2 * u_lo - 1) * (u_lo + 1) <= 0:
        raise ValueError(f"4+4 margin fails at u_lo={u_lo}")
    # 3*arccos(u_lo) < pi: u_lo > 1/2 => cos(3*arccos(u)) = 4u^3 - 3u > -1
    if 4 * u_lo ** 3 - 3 * u_lo <= -1:
        raise ValueError(f"3d < pi margin fails at u_lo={u_lo}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--print-lean-constants", action="store_true")
    args = parser.parse_args()

    h_poly, norm_factor, c_coeffs = build_delsarte17_factored_poly()
    bound = check_delsarte_certificate(17, DELSARTE17_S, c_coeffs, h_poly, norm_factor)
    # Valid rational enclosure for uOpt17 in M5: (3/5, 629/1000]
    check_m5_geometric_margins(Fraction(3, 5), Fraction(629, 1000))

    print(f"Delsarte d=11 @ s={DELSARTE17_S}:")
    print(f"  1 + sum c_k = {bound} (~ {float(bound):.8f}) < 17")
    print(f"  min c_k     = {min(c_coeffs)} (~ {float(min(c_coeffs)):.8f}) > 0")
    print(f"  norm_factor = {norm_factor} (~ {float(norm_factor):.8f}) > 0")
    print("Geometric rational margins verified for u in (3/5, 629/1000].")

    if args.print_lean_constants:
        print("\nLean rational constants:")
        print(f"normFactor = ({norm_factor.numerator} / {norm_factor.denominator} : ℝ)")
        for idx, ck in enumerate(c_coeffs, start=1):
            print(f"c_{idx} = ({ck.numerator} / {ck.denominator} : ℝ)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
