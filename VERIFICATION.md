# Verification of the Euclidean Steiner ratio

[Statement](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json) · [Deposited version](https://zenodo.org/records/25219998)

## Reproduction

The project uses Lean 4.35.0 at [`eb6cafb`](https://github.com/leanprover/lean4/commit/eb6cafb7290e8bd5f2937522d8d804f58f02bafc) and Mathlib at [`56a0058`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). The [manifest](lake-manifest.json) pins all nine dependencies. From the repository root, with Git, Elan and Bash installed, run

```bash
lake exe cache get Mathlib.Analysis.InnerProductSpace.PiL2 \
  Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Tactic.Linarith \
  Mathlib.Tactic.Positivity Mathlib.Tactic.FinCases Mathlib.Tactic.NormNum \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.GCongr \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.Abel Mathlib.Tactic.Module \
  Mathlib.Tactic.FunProp Mathlib.Tactic.Continuity
bash audit.sh
lake build Challenge
lake comparator --config comparator.json
```

The last command requires Linux with a working Bubblewrap installation. [The audit](audit.sh) builds `Solution` with warnings treated as errors, checks the lower bound in the conventional direction and the minimum statement, then prints the axiom dependencies. The four `sorry` warnings in `Challenge` mark the intended proof obligations. Each has a proof in `Solution`, which does not import `Challenge`. There are no unspecified definitions.

## Local checks on 15 December 2026

| Check | Result |
| --- | --- |
| Solution build | All 17 proof modules and `Solution` compiled without warnings. |
| Statement | The separate 77-line `Challenge` elaborated with the four intended proof obligations. |
| Axioms | Each of the four compared declarations uses exactly `propext`, `Classical.choice` and `Quot.sound`. |
| Comparator | The four types matched and Lean’s kernel accepted the exported solution. |
| Second kernel | `con-ron --verified` accepted all 30,418 declarations in the solution export, including dependencies. |
| Advisory check | NanoDa completed with exit status 0 on the same export. |

For the local build, dependency source archives were checked against the Git revisions in the manifest and supplied through local Lake path overrides. Compiled dependencies came from the Mathlib cache. The repository contains neither overrides nor compiled artifacts.

The local environment did not permit Bubblewrap to initialize its nested network namespace. The local comparison therefore used `lake comparator` on the two explicit `leanexport` files with the nested sandbox disabled. The target list followed [Palomar’s export procedure](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/scripts/verify_submission.py). The second kernel binary matched the [Palomar pin](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/checker-revisions.json) for Lean 4.35.0. These are local preparation checks. The [full Palomar workflow](.github/workflows/palomar.yml) runs separately on the public commit.

## Correspondence with version 3

The original archive uses Lean 4.19.0. Its nine Lean project files matched the included SHA-256 manifest. The definitions of `Point`, `length`, `mst`, `smt` and `TheoremOne` are preserved from `lean/Statement.lean`. The proofs from `lean/Audit.lean` appear in `Solution.lean`. The two examples preceding the proofs check by definitional equality that `mst` and `smt` are the graph costs used in the main development.

The port splits `lean/GilbertPollak.lean` into modules and updates imports, Mathlib names, instance selection, simplification and coordinate calculations. The standalone v3 PDF and archive have the following SHA-256 digests.

| Zenodo v3 file | SHA-256 |
| --- | --- |
| [Gilbert-Pollak-Conjecture.pdf](https://zenodo.org/records/25219998/files/Gilbert-Pollak-Conjecture.pdf) | `9571a610db218cfc3d89d72c7f1dca18cba690ad523508666aab9d1f2b28acd9` |
| [Gilbert-Pollak-Conjecture.zip](https://zenodo.org/records/25219998/files/Gilbert-Pollak-Conjecture.zip) | `4b709a1fadbb54a786aa80b963bb1d6f2c2c60a367879a66c60a31c53f7e4f9a` |
