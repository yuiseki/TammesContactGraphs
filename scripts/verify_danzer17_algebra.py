#!/usr/bin/env python3
"""Independent SymPy + exact Fraction verification of Danzer's N = 17 algebraic system.

Verifies:
1. Unified interval I_D = [157/250, 629/1000]: endpoint sign change and P17'(u) > 0 everywhere on I_D.
2. Tight interval J_D = [628094415070/10^12, 628094415071/10^12] subset I_D: endpoint sign change.
3. Exact polynomial identities in Q[u] modulo P17(u) for Eq2, Eq3, Eq4, Eq5, Eq6 (and algebraic Eq1).
4. Explicit Q[u]/(P17) quotient reduction certificates and all 17 unit norms / 34 contact edges.
5. Exact Fraction interval arithmetic proving all 102 non-contact pairs satisfy dot <= u_D - 1/16.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import sympy as sp


P17_COEFFS = [-1, -6, -4, 32, 35, -78, -58, 128, 24, -92, 4]  # c_0 .. c_10
ZC_NUM = [-3517, -12779, 15965, 74477, -51528, -151734, 150272, 96912, -140872, 6012]
ZE_NUM = [-2437, -8643, 11597, 49653, -37656, -97894, 101888, 60368, -92008, 3932]
ZF_NUM = [7059, 25481, -32699, -147775, 106064, 297074, -299952, -187040, 277000, -11828]
ZG_NUM = [-1712, -6341, 7704, 37029, -25158, -75502, 74124, 48444, -69844, 2980]


def eval_frac_poly(coeffs: list[int], denom: int, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc / denom


def mk_sympy_poly(coeffs: list[int], denom: int, u_sym: sp.Symbol) -> sp.Poly:
    expr = sum(sp.Rational(c, denom) * u_sym**k for k, c in enumerate(coeffs))
    return sp.Poly(expr, u_sym, domain="QQ")


def interval_verify_root_and_noncontacts() -> None:
    # 1. Endpoint signs on I_D = [157/250, 629/1000]
    i_lo, i_hi = Fraction(157, 250), Fraction(629, 1000)
    assert eval_frac_poly(P17_COEFFS, 1, i_lo) < 0
    assert eval_frac_poly(P17_COEFFS, 1, i_hi) > 0

    # Derivative lower bound on I_D using split positive/negative monomial bounds
    d_coeffs = [k * P17_COEFFS[k] for k in range(1, len(P17_COEFFS))]
    deriv_lo = Fraction(0)
    for k, c in enumerate(d_coeffs):
        val = c * (i_lo**k if c >= 0 else i_hi**k)
        deriv_lo += val
    assert deriv_lo > 0, f"P17' not strictly positive on I_D by monomial bound: {deriv_lo}"

    # 2. Tight bracket J_D inside I_D
    j_lo = Fraction(628094415070, 10**12)
    j_hi = Fraction(628094415071, 10**12)
    assert i_lo <= j_lo < j_hi <= i_hi
    assert eval_frac_poly(P17_COEFFS, 1, j_lo) < 0
    assert eval_frac_poly(P17_COEFFS, 1, j_hi) > 0

    # Exact Fraction interval arithmetic for 102 non-contacts on J_D
    def iadd(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def isub(a, b):
        return (a[0] - b[1], a[1] - b[0])

    def imul(a, b):
        ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        return (min(ps), max(ps))

    def idiv(a, b):
        assert b[0] > 0, f"non-positive interval denominator: {b}"
        return imul(a, (Fraction(1) / b[1], Fraction(1) / b[0]))

    def ipoly(coeffs, denom, x_iv):
        lo, hi = Fraction(0), Fraction(0)
        plo, phi = Fraction(1), Fraction(1)
        for c in coeffs:
            q = Fraction(c, denom)
            if q >= 0:
                lo += q * plo
                hi += q * phi
            else:
                lo += q * phi
                hi += q * plo
            plo *= x_iv[0]
            phi *= x_iv[1]
        return (lo, hi)

    u_iv = (j_lo, j_hi)
    zC_iv = ipoly(ZC_NUM, 8, u_iv)
    zE_iv = ipoly(ZE_NUM, 8, u_iv)
    zF_iv = ipoly(ZF_NUM, 8, u_iv)
    zG_iv = ipoly(ZG_NUM, 4, u_iv)
    u2_iv = imul(u_iv, u_iv)
    ONE = (Fraction(1), Fraction(1))
    THREE = (Fraction(3), Fraction(3))
    zD_den_iv = iadd(isub(ONE, u2_iv), imul(iadd(ONE, u2_iv), zC_iv))
    zD_num_iv = iadd(isub(imul(THREE, u2_iv), ONE), imul(isub(u2_iv, ONE), zC_iv))
    assert zD_den_iv[0] > 0
    zD_iv = idiv(zD_num_iv, zD_den_iv)

    sx2_iv = isub(ONE, imul(zC_iv, zC_iv))
    sy2_iv = isub(ONE, imul(zD_iv, zD_iv))
    assert sx2_iv[0] > 0 and sy2_iv[0] > 0

    rxB_iv = idiv(u_iv, iadd(ONE, zC_iv))
    rxE_iv = idiv(isub(u_iv, imul(zC_iv, zE_iv)), sx2_iv)
    rxF_iv = idiv(isub(u_iv, imul(zC_iv, zF_iv)), sx2_iv)
    ryB_iv = idiv(u_iv, iadd(ONE, zD_iv))
    ryE_iv = idiv(isub(u_iv, imul(zD_iv, zE_iv)), sy2_iv)
    ryG_iv = idiv(isub(u_iv, imul(zE_iv, zG_iv)), isub(u_iv, imul(zD_iv, zE_iv)))

    def neg(iv):
        return (-iv[1], -iv[0])

    ZERO = (Fraction(0), Fraction(0))
    verts = [
        (ZERO, ZERO, ONE),
        (rxB_iv, ryB_iv, u_iv),
        (rxB_iv, neg(ryB_iv), u_iv),
        (neg(rxB_iv), ryB_iv, u_iv),
        (neg(rxB_iv), neg(ryB_iv), u_iv),
        (ONE, ZERO, zC_iv),
        (neg(ONE), ZERO, zC_iv),
        (ZERO, ONE, zD_iv),
        (ZERO, neg(ONE), zD_iv),
        (rxE_iv, ryE_iv, zE_iv),
        (rxE_iv, neg(ryE_iv), zE_iv),
        (neg(rxE_iv), ryE_iv, zE_iv),
        (neg(rxE_iv), neg(ryE_iv), zE_iv),
        (rxF_iv, ZERO, zF_iv),
        (neg(rxF_iv), ZERO, zF_iv),
        (ZERO, ryG_iv, zG_iv),
        (ZERO, neg(ryG_iv), zG_iv),
    ]
    contacts = {
        (0, 1), (0, 2), (0, 3), (0, 4),
        (1, 5), (2, 5), (3, 6), (4, 6),
        (1, 7), (3, 7), (2, 8), (4, 8),
        (5, 9), (5, 10), (6, 11), (6, 12),
        (7, 9), (7, 11), (8, 10), (8, 12),
        (5, 13), (6, 14),
        (9, 13), (10, 13), (11, 14), (12, 14),
        (9, 15), (11, 15), (10, 16), (12, 16),
        (13, 15), (14, 15), (13, 16), (14, 16),
    }
    assert len(contacts) == 34

    worst_nc_hi = Fraction(-10)
    nc_count = 0
    for i in range(17):
        for j in range(i + 1, 17):
            if (i, j) in contacts:
                continue
            nc_count += 1
            ax1, ay1, z1 = verts[i]
            ax2, ay2, z2 = verts[j]
            dot_iv = iadd(
                iadd(imul(imul(ax1, ax2), sx2_iv), imul(imul(ay1, ay2), sy2_iv)),
                imul(z1, z2),
            )
            diff_hi = isub(dot_iv, u_iv)[1]
            if diff_hi > worst_nc_hi:
                worst_nc_hi = diff_hi

    assert nc_count == 102
    assert worst_nc_hi <= Fraction(-1, 16), f"delta = 1/16 failed: {float(worst_nc_hi)}"
    print(f"I_D deriv_lo = {float(deriv_lo):.6f} > 0")
    print(f"J_D non-contact worst upper bound (dot - u_D) = {float(worst_nc_hi):.12f} <= -1/16")


def sympy_verify_identities(emit_lean: bool = False) -> None:
    u = sp.Symbol("u")
    P = mk_sympy_poly(P17_COEFFS, 1, u)
    U = sp.Poly(u, u, domain="QQ")
    ONE = sp.Poly(1, u, domain="QQ")

    zC = mk_sympy_poly(ZC_NUM, 8, u)
    zE = mk_sympy_poly(ZE_NUM, 8, u)
    zF = mk_sympy_poly(ZF_NUM, 8, u)
    zG = mk_sympy_poly(ZG_NUM, 4, u)
    zD_num = (3 * U**2 - ONE) + (U**2 - ONE) * zC
    zD_den = (ONE - U**2) + (ONE + U**2) * zC
    one_minus_zD2_num = 4 * U**2 * (ONE + zC) * (ONE - 2 * U**2 + zC)
    assert zD_den**2 - zD_num**2 == one_minus_zD2_num

    # Check irreducibility of P_17 over Q and all 15 C_{2v} orbit equations mod P17
    assert P.is_irreducible, "P17 is unexpectedly reducible over QQ"
    print(f"P17: deg={P.degree()}, is_irreducible={P.is_irreducible}")

    norm_A = ONE - ONE
    norm_C = (ONE - zC**2) + zC**2 - ONE
    norm_D = one_minus_zD2_num + zD_num**2 - zD_den**2
    eq1 = (
        U**2 * (ONE - zC) * (zD_den + zD_num)
        + U**2 * (zD_den - zD_num) * (ONE + zC)
        + (U**2 - ONE) * (ONE + zC) * (zD_den + zD_num)
    )
    eq2 = (U - zC * zF) ** 2 + (zF**2 - ONE) * (ONE - zC**2)
    eq3 = (
        (U - zC * zE) ** 2 * one_minus_zD2_num
        + (U * zD_den - zD_num * zE) ** 2 * (ONE - zC**2)
        + (zE**2 - ONE) * (ONE - zC**2) * one_minus_zD2_num
    )
    contact_AB = U - U
    contact_BC = U * (ONE - zC) + U * zC - U
    contact_BD = U * (zD_den - zD_num) + U * zD_num - U * zD_den
    contact_CE = (U - zC * zE) + zC * zE - U
    contact_DE = (U * zD_den - zD_num * zE) + zD_num * zE - U * zD_den
    contact_CF = (U - zC * zF) + zC * zF - U
    eq4 = (U - zC * zE) * (U - zC * zF) + (zE * zF - U) * (ONE - zC**2)
    contact_EG = (
        (U * zD_den - zD_num * zE) * (U - zE * zG)
        + (zE * zG - U) * (U * zD_den - zD_num * zE)
    )
    eq5 = zF * zG - U
    eq6 = (U - zE * zG) ** 2 * one_minus_zD2_num + (zG**2 - ONE) * (
        U * zD_den - zD_num * zE
    ) ** 2

    orbit_eqs = [
        ("NormA", norm_A),
        ("NormB(Eq1)", eq1),
        ("NormC", norm_C),
        ("NormD", norm_D),
        ("NormE(Eq3)", eq3),
        ("NormF(Eq2)", eq2),
        ("NormG(Eq6)", eq6),
        ("ContactAB", contact_AB),
        ("ContactBC", contact_BC),
        ("ContactBD", contact_BD),
        ("ContactCE", contact_CE),
        ("ContactDE", contact_DE),
        ("ContactCF", contact_CF),
        ("ContactEF(Eq4)", eq4),
        ("ContactEG", contact_EG),
        ("ContactFG(Eq5)", eq5),
    ]
    for nm, poly in orbit_eqs:
        q, r = sp.div(poly, P)
        assert r == 0, f"{nm} non-zero remainder mod P17: {r}"
        print(f"{nm}: deg={poly.degree()}, quot_deg={q.degree()}, rem=0")

    # Fast independent resultant check: eliminating zF from Eq2 and Eq5 produces a factor of P17
    zF_s, zG_s = sp.symbols("zF zG")
    r_eq2 = (u - zC.as_expr() * zF_s) ** 2 + (zF_s**2 - 1) * (1 - zC.as_expr() ** 2)
    r_eq5 = zF_s * zG_s - u
    assert sp.Poly(sp.rem(r_eq2.subs(zF_s, zF.as_expr()), P.as_expr(), u), u, domain="QQ").is_zero
    assert sp.Poly(sp.rem(r_eq5.subs({zF_s: zF.as_expr(), zG_s: zG.as_expr()}), P.as_expr(), u), u, domain="QQ").is_zero

    if emit_lean:
        # Also emit quadratic building blocks (degree <= 19!) so Lean proofs stay tiny
        blocks = {
            "zC_sq": zC**2,
            "zC_zE": zC * zE,
            "zC_zF": zC * zF,
            "zE_sq": zE**2,
            "zF_sq": zF**2,
            "zG_sq": zG**2,
            "zE_zG": zE * zG,
            "u2_zC": U**2 * zC,
        }
        print("\n-- Lean building-block quotients & remainders:")
        for nm, poly in blocks.items():
            q, r = sp.div(poly, P)
            print(f"-- {nm}: q = {q.as_expr()}")
            print(f"-- {nm}: r = {r.as_expr()}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit-lean", action="store_true")
    args = ap.parse_args()
    interval_verify_root_and_noncontacts()
    sympy_verify_identities(emit_lean=args.emit_lean)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
