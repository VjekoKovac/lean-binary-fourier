# Proof of Theorem 1

Crmarić, Kovač and Shiraki establish the two estimates in Theorem 1 by determining the critical one-dimensional Fourier norm, tensorizing, and applying duality. Throughout, torus measure has mass one and lattice measure is counting measure. [arXiv:2507.01359v1, §§1.1, 2–4](https://arxiv.org/html/2507.01359v1)

## Necessary conditions

In dimension one the vector (1,1) of binary coefficients gives the polynomial with values 1 + exp(−2πit). For every real q ≥ 1 its q-th moment equals Γ(q+1)/Γ(q/2+1)². In `GammaMoment.lean`, passing to the interval from −1/2 to 1/2 gives the absolute cosine on a half circle. Evenness and rescaling reduce the formula to an integral of cos(x)ᵠ from 0 to π/2. Substitution y = sin²(x) gives one-half the beta integral with arguments 1/2 and (q+1)/2. Euler’s beta–gamma identity and Legendre’s duplication formula give the stated quotient. The vector has input norm 2 raised to the reciprocal input exponent. Taking logarithms gives the claimed threshold. When q = ∞ the same continuous polynomial has maximum 2.

For the condition p ≤ 2, `Perturbation.lean` uses the paper’s vector (1,ε). A pointwise inequality and orthogonality of the first two harmonics show that its torus L¹ norm is at least 1 + ε²/8 for 0 ≤ ε ≤ 1. On the probability torus this lower bound also holds for its Lᵠ norm when q ≥ 1. Combining it with the binary input norm excludes p > 2. This quantitative estimate supplies the role of the Taylor expansion in §3.1. It handles p = ∞ as well.

## The sharp two-point estimate

Let q > 2 and choose 1/p = log₂(Γ(q+1)/Γ(q/2+1)²)/q. Strict power-mean and pointwise cosine inequalities put the quotient Γ(q+1)/Γ(q/2+1)² strictly between 2 raised to q/2 and 2 raised to q−1. This yields 1 < p < 2 and 1/p + 1/q < 1, the inequalities used in §4. The Lean proof in `FourierRange.lean` obtains them from the moment integral.

Write s for the ratio of the smaller to the larger coefficient magnitude and k = q/2. In the paper's variable x one has s = (x/(1−x)) raised to 1/p for 0 ≤ x ≤ 1/2. Set

```math
K(s,t)=1+2s\cos t+s^2,\qquad
H(s)=\int_0^{2\pi} K(s,t)^k\,dt,\qquad G(s)=(1+s^p)^{q/p}.
```

The normalized function F in §4 is H(s)/(2πG(s)). On −1 < s < 1 the base K is positive. Differentiating under the integral twice and integrating a periodic derivative gives

```math
s(1-s^2)H''(s)+(1+(4k-1)s^2)H'(s)-4k^2sH(s)=0.
```

In detail, applying this differential operator to the integrand gives $2k(1-s^2)\,\partial_t[\sin(t)K(s,t)^{k-1}]$. The boundary term vanishes at both ends. The proof in `TwoPointMoment.lean` bounds the parameter derivatives on compact subrectangles of the open strip. At s = 1 it uses continuity of the moment, so no differentiability at a vanishing kernel is required. This gives the paper’s ODE comparison directly in the ratio coordinate.

The quotient H/G has the required value at zero, and the gamma moment supplies the bound at one. It dips strictly below its initial value just to the right of zero. The residual obtained by applying the ODE to G has the sign-change property derived from the paper’s auxiliary function φ. The proof in `TwoPointComparison.lean` applies this property to rule out a maximum larger than both endpoints. If v is such a maximum, the initial dip forces an earlier interior minimum u. The equation gives a nonpositive residual at u and a nonnegative residual at v, while the strict crossing forces the residual at v to be negative. This proves H ≤ 2πG throughout [0,1]. It also resolves the possible coincidence of the two zeros in the paper’s intermediate-value argument.

## Dimension, endpoints and restriction

For arbitrary complex coefficients, translation on the circle removes their relative phase. Factoring out the larger modulus reduces the inequality to the ratio s in [0,1]. The zero pair is handled directly. The identity at s = 1 uses the Haar moment together with the factor 2π in the angular measure.

The dimension induction splits a binary vector at one coordinate, integrates first in the corresponding torus variable and applies the two-point inequality. Minkowski with exponent q/p moves the remaining integral across the two summands. The induction hypothesis on the two slices gives the ℓᵖ norm on the full cube. Finite counting norms are antitone in p. For q ≤ 2, orthogonality at q = 2 and monotonicity of norms on the probability torus yield the result. For q = ∞, the triangle inequality gives the estimate at p = 1.

The restriction functional pairs a finite array with the Fourier coefficients of a torus function. With the negative phase used for both transforms, the complex **bilinear** pairing identifies its integral with the sum of the pairings of coefficients. Hölder and the norming tests for the dual exponents then give equivalence of the two estimates. For a finite interior output exponent, the norming test has weight equal to the absolute value to the power one less than that exponent, times the complex phase that makes the integrand nonnegative. For exponent one the weight is constant. For exponent infinity, tests supported on measurable subsets recover the essential supremum.

## AI proof and clarity review

A second AI reviewer compared the proof modules with §§2–4 of the arXiv paper. The reviewer contributed the beta-integral and duplication calculation in `GammaMoment.lean` and suggested the periodic-derivative form of the ODE. The independent implementation of that ODE is in `TwoPointMoment.lean`. The following checks distinguish the source review from mechanical acceptance.

1. The variable change sends the paper’s x = 0 to s = 0 and x = 1/2 to s = 1. The gamma identity is used at s = 1, while all divisions by the positive leading coefficient of the ODE concern 0 < s < 1. The endpoint value of the unnormalized moment is 2π times the central binomial coefficient.
2. The sign implication in `residual_neg_of_nonpos` is strict at every later point. The quotient argument therefore gives a contradiction even if the earlier minimum lies at a zero of the residual.
3. In `Phase.lean` the angular shift is the phase difference divided by 2π, which preserves Haar probability. The chosen ratio s is valid for every complex pair after ordering the absolute values. In `FourierTensor.lean`, q/p ≥ 1 is checked before applying Minkowski.
4. In `FourierDuality.lean`, the adjoint identity is bilinear. Testing on the torus and on the binary cube separately recovers both implications. In `FourierTheorem.lean`, the q = 2 branch computes the gamma quotient exactly. The q = ∞ branch forces p = 1.
5. The reviewer built `Solution` with `lake build Solution` and independently imported the public declarations into Lean. From `theorem_1` Lean accepted the conjunction of all three pairwise equivalences. `#print axioms BinaryFourier.theorem_1` reported exactly `[propext, Classical.choice, Quot.sound]`. The comparison against the standalone challenge is a separate check recorded in the project’s verification logs.
