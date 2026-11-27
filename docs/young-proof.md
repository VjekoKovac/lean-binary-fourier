# Proof of Theorem 6

The argument follows §§8–9 of [Crmarić, Kovač and Shiraki, arXiv:2507.01359v1](https://arxiv.org/abs/2507.01359v1). The only analytic change is in the proof of the four-point estimate in §9. The details below record that change.

The indicator of the one-dimensional cube produces convolution coefficients
`1, 2, 1`. Its finite ℓᵠ norm gives the necessary lower bound for 1/p. At q = ∞ its norm is 2. For sufficiency in finite q, monotonicity of counting norms reduces the claim to the critical p. The four-point estimate tensorizes by taking the three possible values of the final output digit, applying Minkowski in ℓᵠ, and then using the induction hypothesis. Triangle inequalities handle arbitrary complex coefficients. At q = ∞, Cauchy–Schwarz on each convolution fiber proves sufficiency for p = 2, and monotonicity gives the remaining input exponents.

## The four-point estimate

Write r = q/p and s = 2r = log₂(2ᵠ+2). The first inequality of Lemma 12 gives, for every t,

```math
2^q(\cosh(t/q)^q-1)\le 2^s(\cosh(t/s)^s-1).
```

For q ≥ 2, the checked proof reuses the binary entropy and scalar comparison from [the Lean Lᵖ Gowers norms project, commit c5977d7](https://github.com/VjekoKovac/lean-lp-gowers-norms/blob/c5977d77a549b2db1c58b2d6d97a87f888dded40/LpGowers/DiscreteScalar.lean). For 1 ≤ q ≤ 2, concavity of log sinh on the positive ray bounds sinh(qu) below by (2 cosh u)ᵠ⁻¹ sinh u. Integrating the derivative comparison and using the double-angle identity bridges q to 2, as in the paper.

Positive pairs can be scaled to `(exp x, exp (−x))` and `(exp y, exp (−y))`. Put v = p(x+y) and b = p(x−y). Holding b fixed gives the paper's curves of fixed ratio of odds, up to exchanging the two inputs. The powered inequality amounts to

```math
H_b(v):=[2(\cosh v+\cosh b)]^r-2\cosh(rv)\ \ge\ [2\cosh(b/p)]^q.
```

The formalization proves that the even function H attains its minimum at v = 0. The needed derivative estimate for r ≥ 1 and v > 0 is

```math
\sinh(rv)\le \sinh(v)[2(1+\cosh v)]^{r-1}.
```

To verify it, set z = exp(−v). The inequalities −log z ≤ 1/z−1 and z/(1+z) ≤ log(1+z) imply −z² log z ≤ (1−z²)log(1+z). Two applications of 1+h ≤ exp h now give

```math
1-z^{2r}\le 1-z^2-2(r-1)z^2\log z
\le (1-z^2)[1+2(r-1)\log(1+z)]
\le (1-z^2)(1+z)^{2(r-1)}.
```

Rewriting this in v gives the derivative estimate. Since cosh b ≥ 1, differentiation gives H′ ≥ 0 on the positive ray. At v = 0 the required inequality is the first inequality of Lemma 12 with t = q(x−y), using cosh(2w)+1 = 2 cosh(w)² and 2ˢ = 2ᵠ+2. Homogeneity removes the positive scales, and continuity includes inputs with zero coefficients.

The formal declarations are `BinaryFourier.FourPoint.cosh_comparison`, `BinaryFourier.FourPoint.curve_minimum`, `BinaryFourier.FourPoint.fourPoint_exp`, `BinaryFourier.FourPoint.critical_fourPointBound`, `BinaryFourier.YoungTensor.hasYoung_of_sharpFourPoint`, and `BinaryFourier.young_characterization`. The proof of Theorem 6 uses no sampled values or transcendental interval certificates. Its real inequalities follow from lemmas on logarithms, real powers, exponentials, derivatives and exact ordered-ring reasoning.

## AI proof and clarity review

A second AI reviewer checked the indicator test, the exponent calculation, the analytic proof of `fourPoint_exp`, the induction on dimension, and the infinite endpoint against the arXiv statements. The reviewer also contributed the separate positive-scaling and continuity lemma in `FourPointNormalize.lean`; the review of that lemma is an author check.

* With the normalized binary entries ordered as above, the odds in the paper’s two coordinates are exp(−2px) and exp(−2py). Their ratio is exp(2b). Fixing b therefore gives exactly the curves in §9, and v = 0 gives the anti-diagonal. Removing the positive common factor changes the values along the curve, so the minimum statement concerns the powered difference H, as displayed above.
* The factor r−1 is nonnegative since the critical exponent has q/p ≥ 1. This justifies replacing cosh b by its lower bound 1 in the derivative estimate, including r = 1. The estimate at v = 0 uses the first half of Lemma 12. Consequently, the computer-assisted second half of that lemma and the subsequent count of stationary points in §9 are unnecessary for this proof.
* At q = 1 the critical exponent is p = 1 and the same proof applies. For finite q the positive threshold excludes p = ∞. For q = ∞ the matching condition on the lattice sums gives injectivity of both coordinate projections on each convolution fiber, as needed for Cauchy–Schwarz. The test records a coefficient of value 2 at the middle point in dimension one.
* The reused proofs can be identified in the original Git tree at the commit linked above. The `LpGowers/DiscreteScalar.lean` source blob is `b5fbccdd6099a511ec624a8b8b585d0401964f40`. The upstream `LICENSE` states Apache License 2.0. The upper-exponent entropy comparison is adapted locally and rechecked with the project toolchain.

The reviewer also built `Solution` and checked that `BinaryFourier.theorem_6` directly supplies the full biconditional for arbitrary extended nonnegative real exponents at least one. `#print axioms BinaryFourier.theorem_6` reported exactly `[propext, Classical.choice, Quot.sound]`.
