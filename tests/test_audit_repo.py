"""Regression tests for scripts/audit_repo.py."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import audit_repo  # noqa: E402


def make_clean_fixture(root: Path) -> None:
    """Create a minimal valid repository matching gln's invariants."""
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n", encoding="utf-8")
    (root / "lake-manifest.json").write_text(
        json.dumps({"version": "1.2.0", "packages": [], "fixedToolchain": True}) + "\n",
        encoding="utf-8",
    )
    (root / "lakefile.toml").write_text(
        'name = "gln"\n'
        'version = "0.1.0"\n'
        'fixedToolchain = true\n'
        'defaultTargets = ["Top8"]\n\n'
        '[[lean_lib]]\n'
        'name = "s0_L0"\n'
        'roots = ["ForMathlib", "Results"]\n'
        'globs = ["ForMathlib", "Results"]\n\n'
        '[[lean_lib]]\n'
        'name = "Top8"\n'
        'roots = []\n'
        'globs = ["Results.All"]\n\n'
        '[[lean_lib]]\n'
        'name = "Challenge"\n'
        'roots = ["Challenge"]\n'
        'globs = ["Challenge"]\n',
        encoding="utf-8",
    )
    (root / "ForMathlib").mkdir()
    (root / "ForMathlib" / "CircleGroupPreliminaries.lean").write_text(
        "module\n\npublic import Mathlib.MeasureTheory.Group.Circle\n",
        encoding="utf-8",
    )
    (root / "Results").mkdir()
    (root / "Results" / "Main.lean").write_text(
        "import ForMathlib.CircleGroupPreliminaries\n\n"
        "namespace Results\n"
        "theorem sample : True := trivial\n"
        "end Results\n",
        encoding="utf-8",
    )
    (root / "Results" / "All.lean").write_text(
        "import Results.Main\n",
        encoding="utf-8",
    )
    (root / "Challenge.lean").write_text(
        "import Mathlib\n\n"
        "namespace Results\n"
        "theorem sample : True := sorry\n"
        "end Results\n",
        encoding="utf-8",
    )
    (root / "comparator.json").write_text(
        json.dumps(
            {
                "challenge_module": "Challenge",
                "solution_module": "Results.All",
                "theorem_names": ["Results.sample"],
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                "enable_nanoda": False,
            }
        )
        + "\n",
        encoding="utf-8",
    )


class AuditRepoTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        make_clean_fixture(self.root)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def run_audit(self, use_rg: bool = False) -> dict:
        return audit_repo.audit_repository(self.root, verify_hashes=False, use_rg=use_rg)

    def test_clean_fixture_passes_python_and_rg(self) -> None:
        self.assertTrue(self.run_audit(use_rg=False)["ok"])
        self.assertTrue(self.run_audit(use_rg=True)["ok"])

    def test_catches_sorry_and_axiom_and_setEnv_and_diagnostics(self) -> None:
        cases = [
            ("sorry_or_admit", "theorem bad : False := sorry\n"),
            ("axiom_decl", "axiom bad : False\n"),
            ("axiom_decl", "@[irreducible] axiom bad : False\n"),
            ("unsafe_decl", "noncomputable unsafe def bad : Nat := 0\n"),
            ("native_decide_or_compiler_trust", "theorem bad : 1 = 1 := by native_decide\n"),
            ("env_mutation_escape", "def bad := setEnv env\n"),
            ("env_mutation_escape", "def bad := addDeclWithoutChecking d\n"),
            ("stray_diagnostic_cmd", "#print Results.sample\n"),
            ("stray_diagnostic_cmd", "#p2m_type_eq_warn a b\n"),
            ("leftover_profiler_or_pp", "set_option profiler true\n"),
            ("leftover_profiler_or_pp", "set_option pp.explicit true in\ntheorem x : True := trivial\n"),
            ("doc_comment_breaking_cmd", "#guard_msgs in\n#print axioms Results.sample\n"),
        ]
        target = self.root / "Results" / "Main.lean"
        original = target.read_text(encoding="utf-8")
        for use_rg in (False, True):
            for expected_tag, snippet in cases:
                with self.subTest(use_rg=use_rg, expected_tag=expected_tag, snippet=snippet.strip()):
                    target.write_text(original + "\n" + snippet, encoding="utf-8")
                    res = self.run_audit(use_rg=use_rg)
                    self.assertFalse(res["ok"])
                    self.assertTrue(any(expected_tag in e for e in res["errors"]), res["errors"])
                    target.write_text(original, encoding="utf-8")

    def test_catches_challenge_escape_hatch_and_manifest_rev_drift(self) -> None:
        chal = self.root / "Challenge.lean"
        orig_chal = chal.read_text(encoding="utf-8")
        chal.write_text(orig_chal + "\naxiom sneaky : False\n", encoding="utf-8")
        res = self.run_audit()
        self.assertFalse(res["ok"])
        self.assertTrue(any("Challenge.lean" in e and "axiom_decl" in e for e in res["errors"]), res["errors"])
        chal.write_text(orig_chal, encoding="utf-8")

        lf = self.root / "lakefile.toml"
        lf.write_text(
            lf.read_text(encoding="utf-8")
            + '\n[[require]]\nname = "mathlib"\nrev = "aaaa"\n',
            encoding="utf-8",
        )
        mp = self.root / "lake-manifest.json"
        mp.write_text(
            json.dumps(
                {
                    "version": "1.2.0",
                    "packages": [{"name": "mathlib", "rev": "bbbb"}],
                    "fixedToolchain": True,
                }
            )
            + "\n",
            encoding="utf-8",
        )
        res2 = self.run_audit()
        self.assertFalse(res2["ok"])
        self.assertTrue(any("Dependency revision drift" in e for e in res2["errors"]), res2["errors"])

    def test_allows_partial_prime_and_leading_comments_and_protected_theorem(self) -> None:
        target = self.root / "Results" / "Main.lean"
        target.write_text(
            "/- header comment -/\n-- line comment\nprelude\n"
            "import ForMathlib.CircleGroupPreliminaries\n\n"
            "namespace Results\n"
            "protected theorem sample : True := by\n"
            "  have partial' : True := trivial\n"
            "  exact partial'\n"
            "end Results\n",
            encoding="utf-8",
        )
        self.assertTrue(self.run_audit(use_rg=False)["ok"])
        self.assertTrue(self.run_audit(use_rg=True)["ok"])

    def test_catches_broken_leaf_glob_duplicate_glob_and_forbidden_lake_option(self) -> None:
        lf = self.root / "lakefile.toml"
        orig = lf.read_text(encoding="utf-8")

        # Nonexistent leaf glob under roots=[]
        lf.write_text(orig.replace('globs = ["Results.All"]', 'globs = ["Results.Missing"]'), encoding="utf-8")
        res = self.run_audit()
        self.assertFalse(res["ok"])
        self.assertTrue(any("Broken lakefile.toml globs" in e for e in res["errors"]), res["errors"])

        # Duplicate exact leaf glob
        lf.write_text(
            orig + '\n[[lean_lib]]\nname = "dup"\nroots = []\nglobs = ["Results.All"]\n',
            encoding="utf-8",
        )
        res2 = self.run_audit()
        self.assertFalse(res2["ok"])
        self.assertTrue(any("Duplicate exact lakefile.toml globs" in e for e in res2["errors"]), res2["errors"])

        # Forbidden leanOption in lakefile.toml
        lf.write_text(
            orig + '\nleanOptions = [{name = "debug.skipKernelTC", value = true}]\n',
            encoding="utf-8",
        )
        res3 = self.run_audit()
        self.assertFalse(res3["ok"])
        self.assertTrue(any("Forbidden leanOption" in e for e in res3["errors"]), res3["errors"])

    def test_catches_missing_challenge_target_and_lakefile_fixed_toolchain(self) -> None:
        lf = self.root / "lakefile.toml"
        orig = lf.read_text(encoding="utf-8")
        lf.write_text(orig.split('[[lean_lib]]\nname = "Challenge"')[0], encoding="utf-8")
        res = self.run_audit()
        self.assertFalse(res["ok"])
        self.assertTrue(any("Challenge.lean is not covered" in e for e in res["errors"]), res["errors"])

        lf.write_text(orig.replace("fixedToolchain = true\n", ""), encoding="utf-8")
        res2 = self.run_audit()
        self.assertFalse(res2["ok"])
        self.assertTrue(any("lakefile.toml fixedToolchain" in e for e in res2["errors"]), res2["errors"])

    def test_catches_orphan_module_and_broken_import(self) -> None:
        orphan = self.root / "ForMathlib" / "Orphan.lean"
        orphan.write_text("theorem unused : True := trivial\n", encoding="utf-8")
        res = self.run_audit()
        self.assertFalse(res["ok"])
        self.assertTrue(any("Orphan modules" in e for e in res["errors"]), res["errors"])
        orphan.unlink()

        main_p = self.root / "Results" / "Main.lean"
        main_p.write_text("import ForMathlib.DoesNotExist\n" + main_p.read_text(encoding="utf-8"), encoding="utf-8")
        res2 = self.run_audit()
        self.assertFalse(res2["ok"])
        self.assertTrue(any("Broken local imports" in e for e in res2["errors"]), res2["errors"])

    def test_catches_signature_mismatch_and_unauthorized_axiom(self) -> None:
        main_p = self.root / "Results" / "Main.lean"
        orig = main_p.read_text(encoding="utf-8")
        main_p.write_text(orig.replace("theorem sample : True", "theorem sample : 1 = 1"), encoding="utf-8")
        res = self.run_audit()
        self.assertFalse(res["ok"])
        self.assertTrue(any("Signature mismatch" in e for e in res["errors"]), res["errors"])
        main_p.write_text(orig, encoding="utf-8")

        comp_p = self.root / "comparator.json"
        comp = json.loads(comp_p.read_text(encoding="utf-8"))
        comp["permitted_axioms"].append("Lean.ofReduceBool")
        comp_p.write_text(json.dumps(comp) + "\n", encoding="utf-8")
        res2 = self.run_audit()
        self.assertFalse(res2["ok"])
        self.assertTrue(any("Unauthorized axioms" in e for e in res2["errors"]), res2["errors"])

    def test_catches_nested_challenge_file_sorry_under_rg(self) -> None:
        nested = self.root / "ForMathlib" / "Challenge.lean"
        nested.write_text("theorem bad : False := sorry\n", encoding="utf-8")
        main_p = self.root / "Results" / "Main.lean"
        main_p.write_text("import ForMathlib.Challenge\n" + main_p.read_text(encoding="utf-8"), encoding="utf-8")
        res = self.run_audit(use_rg=True)
        self.assertFalse(res["ok"])
        self.assertTrue(any("sorry_or_admit" in e for e in res["errors"]), res["errors"])

    def test_catches_fixed_toolchain_false_and_crlf(self) -> None:
        mp = self.root / "lake-manifest.json"
        mp.write_text(mp.read_text(encoding="utf-8").replace("true", "false"), encoding="utf-8")
        res = self.run_audit()
        self.assertFalse(res["ok"])
        self.assertTrue(any("fixedToolchain" in e for e in res["errors"]), res["errors"])

        main_p = self.root / "Results" / "Main.lean"
        main_p.write_bytes(main_p.read_bytes().replace(b"\n", b"\r\n"))
        res2 = self.run_audit()
        self.assertFalse(res2["ok"])
        self.assertTrue(any("CR/CRLF" in e for e in res2["errors"]), res2["errors"])

    def test_lake_glob_precedence_matches_findSomeRev(self) -> None:
        lake_data = {
            "lean_lib": [
                {"name": "L0", "roots": ["Foo"], "globs": ["Foo"]},
                {"name": "L1", "roots": ["Foo.Bar"], "globs": ["Foo.Bar"]},
                {"name": "one", "roots": [], "globs": ["Foo.Bar"]},
            ]
        }
        resolver = audit_repo.build_lake_module_resolver(lake_data)
        self.assertEqual(resolver("Foo.Baz")["name"], "L0")
        self.assertEqual(resolver("Foo.Bar.Sub")["name"], "L1")
        self.assertEqual(resolver("Foo.Bar")["name"], "one")


if __name__ == "__main__":
    unittest.main()
