# Independent AI review of the target statements

I compared the uploaded TeX labeled `thm:main` and `thm:Young` with Tonći Crmarić, Vjekoslav Kovač and Shobu Shiraki, *Inequalities in Fourier analysis on binary cubes*, arXiv:2507.01359v1 (2 July 2025), §§1.1–1.2. The statements agree. The uploaded manuscript adds a reference after Theorem 6. The reference does not change its hypotheses or conclusion. This is an AI review. No human sign-off is claimed.

Sources: [version record](https://arxiv.org/abs/2507.01359v1), [full text](https://arxiv.org/html/2507.01359v1).

## Statement inventory

For both theorems the exponents range independently over the closed extended interval from 1 to infinity. Write `a = 1/p`, `b = 1/q`, with reciprocal zero at infinity. The conjugate exponents have reciprocals `1−a` and `1−b`. All dimension quantifiers concern positive integers. All estimates have constant exactly 1.

| Paper clause | Mathematical content |
| --- | --- |
| Theorem 1(1), (1.4) | For every dimension and every complex coefficient array supported in the binary cube, its Fourier synthesis has torus Lᵠ norm at most the counting ℓᵖ norm of the array. |
| Theorem 1(2), (1.5) | For every dimension and every complex Lᵠ′ function on the torus, its Fourier coefficients at **all** binary lattice points have counting ℓᵖ′ norm at most the input Lᵠ′ norm. |
| Theorem 1(3), (1.6) | For q = ∞ require a ≥ 1. For finite q ≥ 2 require a ≥ log₂(Γ(q+1)/Γ(q/2+1)²)/q. For 1 ≤ q < 2 require a ≥ 1/2. Each estimate in (1) and (2) separately characterizes this range. |
| Theorem 6(1), (1.16) | For every dimension and every pair of complex binary-supported arrays f,g, their ordinary integer-lattice convolution has counting ℓᵠ norm at most the product of the two counting ℓᵖ norms. |
| Theorem 6(2), (1.17) | For finite q require a ≥ log₂(2ᵠ+2)/(2q). For q = ∞ require a ≥ 1/2. The estimate and the range imply each other. |

The period of each torus coordinate is one and its Haar measure has mass one. L∞ uses the essential supremum. Counting measure on the frequency cube assigns mass one to each point. Both Fourier formulas use the phase with a minus sign. A restriction input may be any representative with finite Lᵠ′ norm and almost-everywhere strong measurability. Giving coefficients on the binary cube parametrizes exactly the supported lattice functions by extension by zero. Each convolution output is supported in the ternary cube, since each coordinate sums as an ordinary integer. For example, in dimension one the convolution coefficients of (1,1) with itself are (1,2,1).

Endpoint checks give p ≤ 2 in Theorem 1 at q = 1 or 2 and p = 1 at q = ∞. In Theorem 6, q = 1 forces p = 1 and q = ∞ permits p ≤ 2. The case q = 2 in Theorem 6 and the case q = 4 in Theorem 1 both have boundary p = 4/log₂6.

## Proof review notes

* In §3.1 the one-dimensional equal-coefficient test gives the Gamma threshold at finite q. The perturbation (1,ε) gives p ≤ 2. For p = ∞ and finite q, the input norm of that perturbation is identically one for 0 < ε < 1, so the same second-order expansion rules it out directly.
* In §4 the three weak sign inequalities for the coefficient c at a minimum, maximum and minimum do not, by the intermediate value theorem alone, force two **distinct** zeros. The subsequent derivative calculation gives the needed stronger information: in increasing x, c is strictly positive before its unique zero and strictly negative after it. If F has a maximum above one, let v be an interior maximizer. The strict local maximum at 0 gives an interior minimizer u of F on [0,v]. The ODE gives c(u) ≤ 0 and c(v) ≥ 0. The strict sign pattern and u < v give c(v) < 0. This proves the contradiction with the same ODE and sign analysis.
* In §9 the numerical minimum reported for a transcendental expression is evidence for a bound. A formal proof following this route must certify the full rectangle and the derivative bounds used to pass from grid nodes to arbitrary points. A mesh using steps 1/700 and 1/300 and the paper’s derivative bounds 7 and 3 loses at most 1/100 using the nearest node in each coordinate. The finite grid has 2,101 × 901 = 1,893,001 nodes. The ODE simplifications and numerical computations in the paper do not constitute Lean proof terms.

## Lean target review

I read the standalone `Challenge.lean` and the operator definitions in `BinaryFourier/Definitions.lean`. In the challenge, `theorem_1` conjoins two separate biconditionals with the same exponent range. This implies equivalence of each pair of the three conditions. Replacing the pair with a single biconditional between the conjunction and the exponent range would weaken the necessary direction. `theorem_6` is one biconditional. Each challenge theorem has only the lower bounds on p and q as assumptions.

I inspected the imported mathlib definitions. `UnitAddTorus.mFourier` multiplies coordinate characters, and `fourier_coe_apply` identifies their period-one positive phase. Synthesis supplies the negated frequency. `mFourierCoeff` introduces its own negative sign in the integral and uses the product of normalized Haar measures through the local measure instance in `Mathlib.Analysis.Fourier.AddCircleMulti`. `haar` supplies the same measure to the Lᵠ norm and `MemLp`. The operation `ENNReal.conjExponent` gives ∞ at 1 and 1 at ∞. `reciprocal` takes the inverse before converting to a real number, so its value at ∞ is zero. The finite branches bound q.toReal away from zero through 1 ≤ q and q ≠ ∞.

`Cube d` and `SumCube d` give respectively binary and ternary coordinates. Reading the `.val` of each summand before addition retains 1 + 1 = 2. Each pair with integer sum z occurs exactly once in the double sum. Norms use `Measure.count`, and `HasRestriction` includes all `MemLp` representatives. These definitions preserve the statement for finite exponents and both infinite endpoints.

The inspected full-target challenge has SHA-256 `246ab130c9cde34fec24862cc2efef1983c7e4a175fe4c444d0d10eb10277a21`. Its target declarations contain proof placeholders for comparison; reading this file does not certify either target.
