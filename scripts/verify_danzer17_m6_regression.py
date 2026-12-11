#!/usr/bin/env python3
"""Danzer N=17 contact graph regression check for M6c pruning filters.

Constructs the spherical contact graph and tangent-plane rotation system of Danzer's N=17
configuration directly from the exact algebraic specification in `scripts/verify_danzer17_algebra.py`
(M3), verifies all known combinatorial invariants (n=17, E=34, F=19, n3=4, n4=9, n5=4,
f3=8, f4=11, f5=f6=f7=0), and confirms it passes `independent_class_filter_m6` on both
`--max-face 6` and `--max-face 7` (A1, A3, A4, C1a).

Epistemic note:
- Passing this regression check is a necessary sanity test on local/combinatorial constraints,
  NOT a proof of filter soundness and NOT a claim that Danzer's configuration is globally optimal.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import random
import subprocess
import sys

# Exact algebraic polynomials from M3 (`Danzer17/Root.lean`, `Danzer17/Coords.lean`,
# and `scripts/verify_danzer17_algebra.py`).
P17_COEFFS = [-1, -6, -4, 32, 35, -78, -58, 128, 24, -92, 4]
ZC_NUM = [-3517, -12779, 15965, 74477, -51528, -151734, 150272, 96912, -140872, 6012]
ZE_NUM = [-2437, -8643, 11597, 49653, -37656, -97894, 101888, 60368, -92008, 3932]
ZF_NUM = [7059, 25481, -32699, -147775, 106064, 297074, -299952, -187040, 277000, -11828]
ZG_NUM = [-1712, -6341, 7704, 37029, -25158, -75502, 74124, 48444, -69844, 2980]

DANZER17_CONTACTS: list[tuple[int, int]] = [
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


def _eval_poly(coeffs: list[int], denom: int, x: float) -> float:
    acc = 0.0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc / denom


def _dot(a: tuple[float, float, float], b: tuple[float, float, float]) -> float:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _sub(a: tuple[float, float, float], b: tuple[float, float, float]) -> tuple[float, float, float]:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def _scale(s: float, a: tuple[float, float, float]) -> tuple[float, float, float]:
    return (s * a[0], s * a[1], s * a[2])


def _cross(a: tuple[float, float, float], b: tuple[float, float, float]) -> tuple[float, float, float]:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def _norm(a: tuple[float, float, float]) -> float:
    return math.sqrt(_dot(a, a))


def compute_danzer17_points() -> tuple[float, list[tuple[float, float, float]]]:
    """Evaluate u_D inside J_D and all 17 unit-sphere coordinates."""
    # Midpoint of tight bracket J_D = [628094415070/10^12, 628094415071/10^12]
    u = float(Fraction(6280944150705, 10**13))
    # Refine u with 5 Newton steps on P17(u) = 0
    for _ in range(5):
        val = _eval_poly(P17_COEFFS, 1, u)
        dval = sum(k * P17_COEFFS[k] * (u ** (k - 1)) for k in range(1, len(P17_COEFFS)))
        u -= val / dval

    zC = _eval_poly(ZC_NUM, 8, u)
    zE = _eval_poly(ZE_NUM, 8, u)
    zF = _eval_poly(ZF_NUM, 8, u)
    zG = _eval_poly(ZG_NUM, 4, u)
    zD = ((3 * u * u - 1) + (u * u - 1) * zC) / ((1 - u * u) + (1 + u * u) * zC)

    sx = math.sqrt(1.0 - zC * zC)
    sy = math.sqrt(1.0 - zD * zD)

    rxB = u / (1.0 + zC)
    rxE = (u - zC * zE) / (1.0 - zC * zC)
    rxF = (u - zC * zF) / (1.0 - zC * zC)
    ryB = u / (1.0 + zD)
    ryE = (u - zD * zE) / (1.0 - zD * zD)
    ryG = (u - zE * zG) / (u - zD * zE)

    raw_coords = [
        (0.0, 0.0, 1.0),
        (rxB * sx, ryB * sy, u),
        (rxB * sx, -ryB * sy, u),
        (-rxB * sx, ryB * sy, u),
        (-rxB * sx, -ryB * sy, u),
        (sx, 0.0, zC),
        (-sx, 0.0, zC),
        (0.0, sy, zD),
        (0.0, -sy, zD),
        (rxE * sx, ryE * sy, zE),
        (rxE * sx, -ryE * sy, zE),
        (-rxE * sx, ryE * sy, zE),
        (-rxE * sx, -ryE * sy, zE),
        (rxF * sx, 0.0, zF),
        (-rxF * sx, 0.0, zF),
        (0.0, ryG * sy, zG),
        (0.0, -ryG * sy, zG),
    ]
    for i, pt in enumerate(raw_coords):
        assert abs(_norm(pt) - 1.0) < 1e-11, f"vertex {i} norm error: {_norm(pt)}"

    contact_set = set(DANZER17_CONTACTS)
    for i in range(17):
        for j in range(i + 1, 17):
            d = _dot(raw_coords[i], raw_coords[j])
            if (i, j) in contact_set:
                assert abs(d - u) < 1e-11, f"contact ({i},{j}) dot error: {d} vs {u}"
            else:
                assert d < u - 0.05, f"non-contact ({i},{j}) too close: {d} vs {u}"

    return u, raw_coords


def build_danzer17_rotation_system() -> list[list[int]]:
    """Build clockwise tangent-plane rotation system (matching plantri planar_code convention)."""
    _, pts = compute_danzer17_points()
    nbrs: list[list[int]] = [[] for _ in range(17)]
    for u, v in DANZER17_CONTACTS:
        nbrs[u].append(v)
        nbrs[v].append(u)

    adj: list[list[int]] = []
    for i in range(17):
        p = pts[i]
        # Construct right-handed tangent basis (e1, e2) at p with e1 x e2 = p
        ref = (1.0, 0.0, 0.0) if abs(p[0]) < 0.8 else (0.0, 1.0, 0.0)
        e1_raw = _sub(ref, _scale(_dot(ref, p), p))
        e1 = _scale(1.0 / _norm(e1_raw), e1_raw)
        e2 = _cross(p, e1)

        # Sort neighbors by polar angle (clockwise around outward normal p = descending atan2)
        def angle_key(j: int) -> float:
            q = pts[j]
            t = _sub(q, _scale(_dot(q, p), p))
            return -math.atan2(_dot(t, e2), _dot(t, e1))

        adj.append(sorted(nbrs[i], key=angle_key))
    return adj


def encode_planar_code(adj: list[list[int]]) -> bytes:
    """Encode a planar rotation system (0-indexed) as `>>planar_code<<` bytes."""
    n = len(adj)
    out = bytearray(b">>planar_code<<")
    out.append(n)
    for nbrs in adj:
        for v in nbrs:
            out.append(v + 1)
        out.append(0)
    return bytes(out)


def relabel_rotation_system(adj: list[list[int]], perm: list[int]) -> list[list[int]]:
    """Relabel vertices by bijection `perm` (old_v -> new_v), preserving cyclic order."""
    n = len(adj)
    new_adj: list[list[int]] = [[] for _ in range(n)]
    for old_u in range(n):
        new_u = perm[old_u]
        new_adj[new_u] = [perm[old_v] for old_v in adj[old_u]]
    return new_adj


def walk_faces(adj: list[list[int]]) -> list[list[int]]:
    n = len(adj)
    pos_in = [{v: idx for idx, v in enumerate(adj[u])} for u in range(n)]
    used: set[tuple[int, int]] = set()
    faces: list[list[int]] = []
    for u in range(n):
        for v in adj[u]:
            if (u, v) in used:
                continue
            face: list[int] = []
            a, b = u, v
            while (a, b) not in used:
                used.add((a, b))
                face.append(a)
                idx = pos_in[b][a]
                nxt = adj[b][(idx - 1) % len(adj[b])]
                a, b = b, nxt
            faces.append(face)
    return faces


def verify_danzer17_regression(filter_bin: Path, pc_out: Path | None = None) -> dict:
    adj = build_danzer17_rotation_system()
    faces = walk_faces(adj)

    n = len(adj)
    e = sum(len(nbrs) for nbrs in adj) // 2
    f = len(faces)
    degs = [len(nbrs) for nbrs in adj]
    n3 = sum(1 for d in degs if d == 3)
    n4 = sum(1 for d in degs if d == 4)
    n5 = sum(1 for d in degs if d == 5)
    flens = [len(fc) for fc in faces]
    f3 = sum(1 for L in flens if L == 3)
    f4 = sum(1 for L in flens if L == 4)
    f5 = sum(1 for L in flens if L == 5)
    f6 = sum(1 for L in flens if L == 6)
    f7 = sum(1 for L in flens if L == 7)

    expected = {
        "n": 17, "E": 34, "F": 19,
        "n3": 4, "n4": 9, "n5": 4,
        "f3": 8, "f4": 11, "f5": 0, "f6": 0, "f7": 0,
    }
    actual = {
        "n": n, "E": e, "F": f,
        "n3": n3, "n4": n4, "n5": n5,
        "f3": f3, "f4": f4, "f5": f5, "f6": f6, "f7": f7,
    }
    assert actual == expected, f"Danzer N=17 invariant mismatch: {actual} != {expected}"

    pc_bytes = encode_planar_code(adj)
    if pc_out is not None:
        pc_out.parent.mkdir(parents=True, exist_ok=True)
        pc_out.write_bytes(pc_bytes)

    # Run C filter on original + 5 random relabelings + mirror reflection
    rng = random.Random(20261211)
    variants: list[tuple[str, bytes]] = [("canonical", pc_bytes)]
    for t in range(5):
        perm = list(range(17))
        rng.shuffle(perm)
        variants.append((f"perm_{t}", encode_planar_code(relabel_rotation_system(adj, perm))))
    variants.append(("mirror", encode_planar_code([list(reversed(nbrs)) for nbrs in adj])))

    c_results = {}
    for name, payload in variants:
        proc = subprocess.run(
            [str(filter_bin), "--max-face", "both", "--k", "0", "--json"],
            input=payload,
            capture_output=True,
            check=True,
        )
        res = json.loads(proc.stdout.decode("utf-8"))
        for key in ("max_face_6", "max_face_7"):
            st = res["strata"][key]
            assert st["baseline"] == 1, f"{name} {key} failed baseline: {st}"
            assert st["c1a_anomalies"] == 0, f"{name} {key} C1a anomaly: {st}"
            assert st["pass_a1_edge"] == 1, f"{name} {key} failed A1(i): {st}"
            assert st["pass_a1_tri"] == 1, f"{name} {key} failed A1(ii): {st}"
            assert st["pass_a3"] == 1, f"{name} {key} failed A3: {st}"
            assert st["pass_a4"] == 1, f"{name} {key} failed A4: {st}"
            assert st["pass_all"] == 1, f"{name} {key} failed combined M6: {st}"
        if name == "canonical":
            c_results = res

    return {
        "invariants": actual,
        "variants_checked": [v[0] for v in variants],
        "c_filter_result": c_results,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--filter-bin", type=Path, default=Path("build/independent_class_filter_m6"))
    ap.add_argument("--write-pc", type=Path, default=None)
    args = ap.parse_args()
    out = verify_danzer17_regression(args.filter_bin, args.write_pc)
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
