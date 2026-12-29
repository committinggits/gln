12/25/66–12/25/26,\
anonymous,\
Langlands reciprocity, Ramanujan, Selberg, etc. for $\mathrm{GL}_n$ over number fields, algebraicity of $\lambda = 1/4$ Maass forms, grand Riemann, Riemann and automorphy for motives, Fontaine–Mazur for abelian varieties, etc. may be found in [`Challenge.lean`](Challenge.lean). Eclectic fun, too: cusp forms as covers, and play with anabelian reciprocity.

---

## Toolchain & Building

- **Lean toolchain:** `leanprover/lean4:v4.34.1` ([`lean-toolchain`](lean-toolchain))
- **Mathlib revision:** `d13f23b723b8a846827a245b89c10fc7d3f11612` ([`lake-manifest.json`](lake-manifest.json))
- **Scale:** 129,495 library Lean modules (~18.2M lines) transitively imported by [`Results/All.lean`](Results/All.lean), plus the 37,779-line standalone [`Challenge.lean`](Challenge.lean).

```bash
# Fetch prebuilt Mathlib oleans (recommended)
lake exe cache get

# Build the full library (all modules are transitively imported by Top8 / Results.All)
lake build

# Build the standalone challenge module
lake build Challenge
```

### Build & Hardware Notes

- **Memory / thread stack:** [`lakefile.toml`](lakefile.toml) sets `weakLeanArgs = ["-j4"]` package-wide and `--tstack=400000` (400 MB thread stack) on 9 libraries (3,765 modules), alongside elevated `maxHeartbeats` limits on heavy algebraic-geometry and automorphic modules. Building or exporting the full library requires substantial RAM (100+ GB for full-export kernel rechecking).
- **`LEAN_ABORT_ON_PANIC`:** On Lean `v4.34.1`, four modules under `GaussianModel` trigger non-fatal built-in `simp` simproc panics (`PANIC at Lean.Expr.appArg! ... application expected`). Build without `LEAN_ABORT_ON_PANIC=1`; the resulting proof terms are still independently kernel-checked during export verification.

## Independent Verification

[`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json) define the comparator target (29 flagship `Results.*` theorems and 3,829 auxiliary obligations, permitting only Lean's standard axioms `propext`, `Quot.sound`, and `Classical.choice`).

Published SHA-256 digests (preserved untouched):
- `Challenge.lean`: `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`
- `comparator.json`: `ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e`

To verify exported proofs against `Challenge.lean`:
- On Lean `v4.34.1`, run the standalone [`leanprover/comparator`](https://github.com/leanprover/comparator) binary (which invokes `lake build` and `lean4export` with all required targets: `theorem_names`, permitted axioms, `Quot` builtins, and kernel primitives).
- For isolated cross-machine verification (as in [Andrew Sutherland's verification record](https://math.mit.edu/~drew/gln/)), export `Challenge` and `Results.All` with `lean4export` (`v4.34.0`, passing the complete name list of `theorem_names`, permitted axioms, and comparator built-in primitives), then cross-check the self-contained `.ndjson` exports using Lean `v4.36.0+` (`lake comparator --config comparator.json --challenge-from-export ... --solution-from-export ...`, `leanchecker-paranoid`, `nanoda`) and Lean `v4.37.0-rc2+` (`con-leche --compare`).

## Repository Layout

All 15 top-level directories are transitively imported by [`Results/All.lean`](Results/All.lean):
- `Results/` — Top-level theorem assembly (`Main.lean`, `Definitions.lean`, `Beyond.lean`, `All.lean`) and clause definitions.
- `GaussianModel/`, `AutomorphicForms/`, `Functoriality/`, `Reciprocity/`, `ArtinConjecture/` — Automorphic representations, Langlands functoriality/reciprocity, Maass forms, Arthur parameters, and the Gaussian-model/limit-code proof of `_root_.RiemannHypothesis` and GRH.
- `Motives/`, `AbelianVarieties/`, `AlgebraicGeometry/`, `PadicHodgeTheory/`, `PCurvature/`, `AnabelianGeometry/` — Étale cohomology, Fontaine period rings, abelian varieties, Grothendieck–Katz $p$-curvature, and the Section Conjecture / anabelian reciprocity.
- `AbcConjecture/`, `ZilberPink/` — Internal proof dependencies (used by `AbelianVarieties/`, `GaussianModel/`, and `AnabelianGeometry/`; not exported as standalone challenge statements in `Challenge.lean`).
- `ForMathlib/` — Mathlib extensions and compatibility lemmas.

## Static Integrity Audit

Run the deterministic static audit suite and its regression tests locally (requires Python 3.12+ and optionally `rg`):

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_repo.py --repo .
```
