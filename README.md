# Inequalities in Fourier analysis on binary cubes

Lean 4 formalization of Theorems 1 and 6 of Tonći Crmarić, Vjekoslav Kovač and Shobu Shiraki, *Inequalities in Fourier analysis on binary cubes*. The formalization authors are the three paper authors. Codex generated the proofs and the listed AI reviews. [arXiv:2507.01359v1](https://arxiv.org/abs/2507.01359v1)

Let $B_d=\{0,1\}^d\subset\mathbb Z^d$, $d\ge1$, and $1\le p,q\le\infty$. Use counting measure on the lattice and Haar probability on $\mathbb T^d$. Both Fourier kernels have the negative phase $e^{-2\pi i x\cdot\xi}$. The following characterizations include the endpoints and have constant one in every dimension.

| Theorem | Uniform estimate | Necessary and sufficient condition |
| --- | --- | --- |
| 1 | Fourier synthesis from $\ell^p(B_d)$ to $L^q(\mathbb T^d)$, or equivalently Fourier restriction from $L^{q'}(\mathbb T^d)$ to $\ell^{p'}(B_d)$ | $1/p\ge 1/2$ for $q<2$, $1/p\ge q^{-1}\log_2[\Gamma(q+1)/\Gamma(q/2+1)^2]$ for $2\le q<\infty$, and $p=1$ for $q=\infty$ |
| 6 | Ordinary complex convolution from $\ell^p(B_d)\times\ell^p(B_d)$ to $\ell^q(\mathbb Z^d)$ | $1/p\ge(2q)^{-1}\log_2(2^q+2)$ for $q<\infty$, and $p\le2$ for $q=\infty$ |

Each estimate is universally quantified over all positive dimensions and all inputs. Theorem 1 asserts three-way equivalence. The standalone challenge states two biconditionals with the same exponent condition. The functions on the finite cube parametrize the paper’s supported lattice functions exactly. Separate Lean lemmas establish this correspondence by zero extension. [Challenge](Challenge.lean) · [Proofs](Solution.lean) · [Lattice equivalences](BinaryFourier/Lattice.lean)

## Checking the repository

Install the Lean toolchain named in `lean-toolchain` using elan. Run the following in the repository root. Comparator uses bubblewrap on Linux.

```bash
lake exe cache get
lake build BinaryFourier Challenge Solution
lake env lean Axioms.lean
bash scripts/verify-comparator.sh
```

Comparator checks `BinaryFourier.theorem_1` and `BinaryFourier.theorem_6` with the three permitted axioms `propext`, `Classical.choice` and `Quot.sound`. The two holes in the independently checked challenge are statement placeholders. The complete proof library and `Solution.lean` have zero holes. The `Lean build` GitHub Actions workflow is triggered by a push, a pull request, or manual dispatch. [Verification commands and output](docs/VERIFICATION.md) · [Workflow](.github/workflows/lean.yml)

## Reading the proofs

The Fourier proof derives a differential equation for the radial two-point moment, applies a sign-crossing argument, and lifts the scalar inequality by Fubini and Minkowski. For Young’s inequality the four-point reduction and dimension induction follow the paper. A monotonicity argument on the paper’s curves removes the numerical grid. Each proof narrative identifies the changes and the reused results. [Fourier proof](docs/fourier-proof.md) · [Convolution proof](docs/young-proof.md) · [Independent statement review](docs/statement-review.md)

Palomar’s project directory is the repository root. The two public declarations, their full mathematical statements, authorship and source information are recorded in the metadata. A submission requires the full SHA of the commit visible on the public GitHub repository. [Project metadata](formalization.yaml) · [Comparator configuration](comparator.json) · [Submission instructions](https://palomar-registry.org/how-to-submit)
