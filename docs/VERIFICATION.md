# Verification record

The standalone challenge fixes the operators, the measures, the exponent ranges, and the two named statements. The solution imports the proof library and restates both declarations. The challenge imports only mathlib. The solution import graph has no dependency on the challenge. The two `sorry` terms in the challenge declare the questions for Comparator.

| Check | Artifact |
| --- | --- |
| Independent arXiv-to-Lean comparison of every clause and endpoint | [Statement review](statement-review.md) |
| Checked changes to the paper’s proofs and their hypotheses | [Fourier proof](fourier-proof.md) and [convolution proof](young-proof.md) |
| Separate AI readings of the difficult arguments | [Fourier review](fourier-proof-review.md) and [four-point review](young-proof-review.md) |
| Lean, Lake, mathlib and checker versions and hashes | [Toolchain transcript](checks/toolchain.log) |
| Compilation of both entry points and the project library | [Build transcript](checks/build.log) |
| Axiom reports for the two public theorems and the two lattice equivalences | [Axiom transcript](checks/axioms.log) |
| Comparison of both public declarations and independent kernel replay | [Combined Comparator transcript](checks/comparator.log) |
| Earlier, independent replay of the full convolution theorem | [Theorem 6 transcript](checks/young-comparator.log) |
| Validation of formalization.yaml against schema v0.4 | [Metadata transcript](checks/metadata.log) |

The combined run exited with status 0. Con-ron accepted 52,417 exported declarations, then NanoDa and Lean’s default kernel accepted the solution. The separate axiom audit examined 149 named project declarations. Its four explicit reports cover both main theorems and the two zero-extension equivalences.

## Reproduction

Use Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lake reads the exact dependency revisions from the committed manifest. Run the following at the repository root on Linux with elan and bubblewrap installed.

```bash
lake exe cache get
lake build BinaryFourier Challenge Solution
lake env lean Axioms.lean
bash scripts/verify-comparator.sh comparator.json
```

The last command invokes the toolchain’s `lake comparator`, adding the bundled NanoDa and con-ron checkers to the submitted policy. The submitted policy leaves the list of unspecified definitions empty and names exactly two theorems. The export includes all definitions reachable from their types. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The axiom audit takes place after elaboration and contributes no term to either proof.

The local host used bubblewrap 0.12.0 inside an outer offline network namespace because the host denies loopback configuration by nested bubblewrap. The archived launcher and its namespace check preserve the command used for this environment. The normal Linux and hosted Actions command is the last command above. [Local launcher](checks/workspace/with-offline-namespace.sh) · [Namespace check](checks/workspace/bwrap-in-offline-namespace.py)

## Scope

Both introductory equivalences are unconditional. Their axiom reports contain exactly the three permitted axioms. The two lattice equivalences were checked by Lean and included in the axiom audit. The combined Comparator configuration targets the two introductory theorems. The proof of Theorem 6 uses symbolic inequalities for all real parameters. Exact arithmetic and algebraic side conditions are discharged by Lean tactics including `norm_num`, `positivity`, `ring` and `linarith`; the manuscript’s numerical grid is unnecessary.

The source correspondence and clarity assessments are AI reviews. Manuscript corollaries, the figures and the paper’s numerical grid fall outside the formalization. The transcripts report local checks; GitHub Actions and the Palomar submission service issue their own records for a published commit.
