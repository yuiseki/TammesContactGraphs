import re
import sys
import unittest
from fractions import Fraction
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import verify_m4_certificates as m4  # noqa: E402


def _strip_lean_comments(text: str) -> str:
    """Strip `--` line comments and possibly nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


class TestM4Certificates(unittest.TestCase):
    def test_verify_all_exact_constants(self) -> None:
        res = m4.verify_all_exact(emit_lean=False)
        self.assertEqual(res["w_min"], Fraction(94243, 10_000_000))
        self.assertEqual(res["eta_cert"], Fraction(1, 500_000))
        self.assertEqual(res["c_cert"], Fraction(1, 12))
        self.assertEqual(res["kappa_cert"], Fraction(1, 8_000))
        self.assertEqual(res["r_cert"], Fraction(1, 16_000))
        self.assertEqual(res["delta_gram"], Fraction(1, 2_000_000))
        self.assertLessEqual(res["nonzero_a0"], 400)
        self.assertLessEqual(res["eta_sq_hi"], res["eta_cert"] ** 2)

    def test_rejects_empty_edges(self) -> None:
        with self.assertRaisesRegex(ValueError, "non-empty"):
            m4.check_stress_certificate(
                edges=[],
                weights=[],
                w_min=Fraction(1, 4),
                c_bound=Fraction(1, 2),
                eta_bound=Fraction(0),
            )

    def test_rejects_invalid_w_min(self) -> None:
        edges = [(0, 1), (1, 2)]
        weights = [Fraction(1, 2), Fraction(1, 2)]
        for bad_w_min in (Fraction(0), Fraction(-1, 10), Fraction(1), Fraction(3, 2)):
            with self.subTest(w_min=bad_w_min):
                with self.assertRaisesRegex(ValueError, "0 < w_min < 1"):
                    m4.check_stress_certificate(
                        edges=edges,
                        weights=weights,
                        w_min=bad_w_min,
                        c_bound=Fraction(1, 2),
                        eta_bound=Fraction(0),
                    )

    def test_rejects_unnormalized_or_below_min_weights(self) -> None:
        edges = [(0, 1), (1, 2)]
        with self.assertRaisesRegex(ValueError, "sum to 1"):
            m4.check_stress_certificate(
                edges=edges,
                weights=[Fraction(1, 3), Fraction(1, 3)],
                w_min=Fraction(1, 4),
                c_bound=Fraction(1, 2),
                eta_bound=Fraction(0),
            )
        with self.assertRaisesRegex(ValueError, "w >= w_min"):
            m4.check_stress_certificate(
                edges=edges,
                weights=[Fraction(1, 8), Fraction(7, 8)],
                w_min=Fraction(1, 4),
                c_bound=Fraction(1, 2),
                eta_bound=Fraction(0),
            )

    def test_rejects_large_residual_eta(self) -> None:
        # |E| = 4, w_min = 1/4, c = 1/2 => w_min * c / sqrt(|E|) = 1/16.
        edges = [(0, 1), (1, 2), (2, 3), (0, 3)]
        weights = [Fraction(1, 4)] * 4
        m4.check_stress_certificate(
            edges=edges,
            weights=weights,
            w_min=Fraction(1, 4),
            c_bound=Fraction(1, 2),
            eta_bound=Fraction(1, 17),
        )
        for bad_eta in (Fraction(1, 16), Fraction(1, 10)):
            with self.subTest(eta=bad_eta):
                with self.assertRaisesRegex(ValueError, "eta < w_min"):
                    m4.check_stress_certificate(
                        edges=edges,
                        weights=weights,
                        w_min=Fraction(1, 4),
                        c_bound=Fraction(1, 2),
                        eta_bound=bad_eta,
                    )

    def test_rejects_rank_deficient_matrix(self) -> None:
        # 4x3 matrix whose third column is zero => (I - B0 * A0)[2, 2] = 1 for any B0.
        a0_int = np.array(
            [
                [100, 0, 0],
                [0, 100, 0],
                [0, 0, 0],
                [0, 0, 0],
            ],
            dtype=int,
        )
        b0_int = np.array(
            [
                [100, 0, 0, 0],
                [0, 100, 0, 0],
                [0, 0, 100, 0],
            ],
            dtype=int,
        )
        with self.assertRaises(ValueError):
            m4.check_left_inverse_spectral_certificate(
                a0_int=a0_int,
                b0_int=b0_int,
                sa=100,
                sb=100,
                delta_b=Fraction(10),
                delta_ba=Fraction(1, 2),
                delta_a=Fraction(1, 100),
            )

    def test_m4_lean_and_script_hygiene(self) -> None:
        targets = [
            REPO_ROOT / "TammesContactGraphs" / "LocalOpt" / "SO3Slice.lean",
            REPO_ROOT / "TammesContactGraphs" / "LocalOpt" / "Jamming.lean",
            REPO_ROOT / "TammesContactGraphs" / "Danzer17" / "LocalOptCert.lean",
            REPO_ROOT / "TammesContactGraphs" / "Danzer17" / "LocalOpt.lean",
            REPO_ROOT / "scripts" / "Axioms.lean",
            REPO_ROOT / "scripts" / "verify_m4_certificates.py",
            REPO_ROOT / "tests" / "test_m4_certificates.py",
        ]
        bad_user_path = "/" + "home/" + "yuiseki"
        bad_ws_path = "/" + "Workspaces"
        for path in targets:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(bad_user_path, text, msg=f"Found hardcoded user path in {path}")
            self.assertNotIn(bad_ws_path, text, msg=f"Found hardcoded workspace path in {path}")
            if path.suffix == ".lean":
                code = _strip_lean_comments(text)
                self.assertIsNone(re.search(r"\bsorry\b", code), msg=f"Found sorry in {path}")
                self.assertIsNone(re.search(r"\bnative_decide\b", code), msg=f"Found native_decide in {path}")
                self.assertNotIn("GeometricRigidity.Goal", code, msg=f"Forbidden Goal import in {path}")
                if path.name == "Axioms.lean":
                    axiom_lines = [ln for ln in text.splitlines() if "depends on axioms:" in ln]
                    self.assertGreaterEqual(len(axiom_lines), 22)
                    for ln in axiom_lines:
                        self.assertNotIn("sorryAx", ln)
                        self.assertNotIn("ofReduceBool", ln)


if __name__ == "__main__":
    unittest.main()
