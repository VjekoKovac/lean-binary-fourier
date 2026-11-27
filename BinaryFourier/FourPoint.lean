module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The hyperbolic-cosine comparison of CKS Lemma 12

The binary entropy and scalar inequality proofs below are adapted under Apache-2.0
from `LpGowers/DiscreteScalar.lean`, commit
`c5977d77a549b2db1c58b2d6d97a87f888dded40` of
[lean-lp-gowers-norms](https://github.com/VjekoKovac/lean-lp-gowers-norms).

The monotonicity argument is adapted from the proof of Lemma 12 in Crmarić,
Kovač and Shiraki, *Inequalities in Fourier analysis on binary cubes*,
arXiv:2507.01359. We use the exponential coordinate rather than the hyperbolic
cosine and bound the derivative using the tangent-line inequality for log.
-/

@[expose] public section
noncomputable section
namespace BinaryFourier.FourPoint
open Real

/-- Binary entropy dominates its quadratic lower bound, expressed in odds z. -/
private theorem binary_entropy_lower (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
    4 * z * log 2 ≤ (1+z)^2 * (log (1+z) - z*log z/(1+z)) := by
  let F (x : ℝ) := (1+x)^2 / x * log (1+x) - (1+x) * log x
  have hF (x : ℝ) (hx : 0 < x) :
      HasDerivAt F ((1-1/x^2)*log (1+x) - log x) x := by
    have hall := (((((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).pow 2).div
      (hasDerivAt_id x) hx.ne').mul (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log (by linarith : 1+x ≠ 0))).sub
      (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).mul (Real.hasDerivAt_log hx.ne'))
    convert hall using 1
    · rfl
    dsimp
    field_simp [show 1+x ≠ 0 by linarith]
    ring
  have hanti : AntitoneOn F (Set.Icc z 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro x hx
      exact (hF x (hz.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hF x (hz.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨hx0,hx1⟩ := Set.mem_Ioo.mp (show x ∈ Set.Ioo z 1 by simpa using hx)
    have hx := hz.trans hx0
    rw [(hF x hx).deriv]
    have hlog : x/(1+x) ≤ log (1+x) := by
      convert one_sub_inv_le_log_of_pos (show 0 < 1+x by linarith) using 1
      field_simp
      ring
    have hcoeff : 0 ≤ 1/x^2-1 := by
      rw [le_sub_iff_add_le, zero_add, le_div_iff₀ (by positivity)]
      nlinarith
    have hlogx := Real.one_sub_inv_le_log_of_pos hx
    have h := mul_le_mul_of_nonneg_left hlog hcoeff
    have heq : (1/x^2-1)*(x/(1+x)) = x⁻¹-1 := by
      field_simp
      ring
    rw [heq] at h
    linarith
  have hh := hanti ⟨le_rfl, hz'⟩ ⟨hz', le_rfl⟩ hz'
  dsimp [F] at hh
  norm_num at hh
  field_simp at hh ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1+z by linarith)]



private def binaryPhi (a s : ℝ) := exp (s * log (1+exp (a/s))) - exp (s*log 2 + a/2)

private theorem binaryPhi_deriv (a s : ℝ) (hs : 0 < s) :
    HasDerivAt (binaryPhi a)
      (exp (s*log (1+exp (a/s))) * (log (1+exp (a/s)) - exp (a/s)*log (exp (a/s))/(1+exp (a/s))) -
        exp (s*log 2 + a/2)*log 2) s := by
  have ha := ((hasDerivAt_const s a).div (hasDerivAt_id s) hs.ne').exp
  have hlog := ((hasDerivAt_const s (1:ℝ)).add ha).log (by dsimp; positivity)
  have H := ((hasDerivAt_id s).mul hlog).exp.sub (((hasDerivAt_id s).mul_const (log 2)).add_const (a/2)).exp
  convert H using 1
  · rfl
  dsimp
  simp only [log_exp]
  field_simp
  ring

/-- Monotonicity in the exponent from the proof of CKS Lemma 12. Writing
a=-2u converts this into monotonicity of 2^s (cosh(u/s)^s-1). -/
private theorem binaryPhi_mono (a : ℝ) (ha : a ≤ 0) :
    MonotoneOn (binaryPhi a) (Set.Ici 2) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro s hs
    exact (binaryPhi_deriv a s (lt_of_lt_of_le (by norm_num) hs)).continuousAt.continuousWithinAt
  · intro s hs
    exact (binaryPhi_deriv a s (lt_of_lt_of_le (by norm_num) (interior_subset hs))).differentiableAt.differentiableWithinAt
  intro s hsi
  have hs2 : 2 < s := by simpa using hsi
  have hs : 0 < s := by linarith
  rw [(binaryPhi_deriv a s hs).deriv, sub_nonneg]
  let z := exp (a/s)
  let r := exp (a/s/2)
  have hz : 0 < z := exp_pos _
  have hz1 : z ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ha hs.le)
  have hr : 0 < r := exp_pos _
  have hrz : r^2 = z := by dsimp [r,z]; rw [sq, ← exp_add]; congr 1; ring
  have hB : 0 < 1+z := by positivity
  have hrB : 2*r / (1+z) ≤ 1 := by
    apply (div_le_iff₀ hB).mpr
    nlinarith [sq_nonneg (1-r)]
  have hrat := Real.rpow_le_rpow_of_exponent_ge (show 0 < 2*r/(1+z) by positivity) hrB hs2.le
  rw [Real.rpow_two, Real.div_rpow (by positivity) hB.le] at hrat
  have hi := binary_entropy_lower z hz hz1
  have hfrac : (2*r/(1+z))^2*log 2 ≤ log (1+z) - z*log z/(1+z) := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [mul_pow, hrz, mul_comm (log _ - _)]
    norm_num only [Nat.reducePow, one_div] at *
    linarith
  have hratio := (mul_le_mul_of_nonneg_right hrat (Real.log_nonneg (by norm_num))).trans hfrac
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hB _)] at hratio
  have he1 : exp (s*log (1+z)) = (1+z)^s := by rw [Real.rpow_def_of_pos hB]; congr 1; ring
  have he2 : exp (s*log 2+a/2) = (2*r)^s := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by norm_num) hr.ne']
    dsimp [r]
    rw [log_exp]
    congr 1
    field_simp
  change exp (s*log 2+a/2)*log 2 ≤ exp (s*log (1+z)) * (log (1+z)-z*log z/(1+z))
  rw [he1,he2]
  simpa [mul_comm] using hratio



private theorem binaryPhi_log (v t s : ℝ) (hv : 0 < v) :
    binaryPhi (t*log v) s =
      (1+v^(t/s))^s - 2^s * v^(t/2) := by
  unfold binaryPhi
  have heq (s : ℝ) : exp (t*log v/s) = v^(t/s) := by
    rw [Real.rpow_def_of_pos hv]
    congr 1
    ring
  rw [heq, Real.exp_add, heq, Real.rpow_def_of_pos (show 0 < 1+v^(t/s) by positivity),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [mul_comm s]

private theorem binary_scalar_normalized (p t v : ℝ) (hp : 2 ≤ p) (ht : p ≤ t)
    (hv : 0 < v) (hv' : v ≤ 1) :
    (1+v^(t/p))^p + (2^t-2^p)*v^(t/2) ≤ (1+v)^t := by
  have ht' : 0 < t := by linarith
  have hh := binaryPhi_mono (t*log v)
    (mul_nonpos_of_nonneg_of_nonpos ht'.le (Real.log_nonpos hv.le hv')) hp (hp.trans ht) ht
  rw [binaryPhi_log v t p hv, binaryPhi_log v t t hv, div_self ht'.ne', Real.rpow_one] at hh
  linarith

/-- Section 8, the sharp scalar estimate for all real t ≥ p ≥ 2 and
nonnegative inputs. Taking t=log₂(2^p+2d) gives the coefficient 2d. -/
theorem binary_scalar_inequality (p t : ℝ) (hp : 2 ≤ p) (ht : p ≤ t)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^(t/p)+y^(t/p))^p + (2^t-2^p)*(x*y)^(t/2) ≤ (x+y)^t := by
  have hpp : 0 < p := by linarith
  have htt : 0 < t := by linarith
  have htp : 0 < t/p := div_pos htt hpp
  wlog hyx : y ≤ x generalizing x y
  · simpa only [add_comm (y^(t/p)), mul_comm y x, add_comm y x] using
      this y x hy hx (le_of_not_ge hyx)
  rcases hy.eq_or_lt with rfl | hy'
  · simp [Real.zero_rpow htp.ne', Real.zero_rpow (by linarith : t/2 ≠ 0),
      ← Real.rpow_mul hx, div_mul_cancel₀ _ hpp.ne']
  have hx' : 0 < x := hy'.trans_le hyx
  let v := y/x
  have hv : 0 < v := div_pos hy' hx'
  have hv' : v ≤ 1 := (div_le_one hx').mpr hyx
  have hyv : y = x*v := by dsimp [v]; field_simp
  have hnorm := mul_le_mul_of_nonneg_left (binary_scalar_normalized p t v hp ht hv hv') (Real.rpow_nonneg hx t)
  rw [hyv]
  have he (a b : ℝ) : (x^a)^b = x^(a*b) := (Real.rpow_mul hx _ _).symm
  have h1 : (x^(t/p) + (x*v)^(t/p))^p = x^t*(1+v^(t/p))^p := by
    rw [Real.mul_rpow hx hv.le, ← mul_one_add, Real.mul_rpow (by positivity) (by positivity),
      he, div_mul_cancel₀ _ hpp.ne']
  have h2 : (x*(x*v))^(t/2) = x^t*v^(t/2) := by
    rw [← mul_assoc, ← sq, Real.mul_rpow (by positivity) hv.le, ← Real.rpow_natCast_mul hx]
    rw [show (↑(2:ℕ):ℝ)*(t/2) = t by push_cast; ring]
  rw [h1,h2,← mul_one_add, Real.mul_rpow hx (by positivity)]
  linarith



/-- Exponent form of the comparison for exponents at least two. -/
private theorem cosh_comparison_large {q s : ℝ} (hq : 2 ≤ q) (hqs : q ≤ s) (t : ℝ) :
    2^q * ((cosh (t/q))^q - 1) ≤ 2^s * ((cosh (t/s))^s - 1) := by
  have hs : 0 < s := by linarith
  have H := binary_scalar_inequality q s hq hqs (exp (t/s)) (exp (-(t/s)))
    (exp_pos _).le (exp_pos _).le
  have hc (r : ℝ) : exp (t/r) + exp (-(t/r)) = 2*cosh (t/r) := by
    rw [Real.cosh_eq]; ring
  rw [← exp_mul, ← exp_mul, show t/s*(s/q) = t/q by field_simp,
    show -(t/s)*(s/q) = -(t/q) by field_simp,
    ← exp_add, add_neg_cancel, exp_zero, one_rpow, mul_one, hc, hc,
    Real.mul_rpow (by norm_num) (cosh_pos _).le,
    Real.mul_rpow (by norm_num) (cosh_pos _).le] at H
  linarith

/-- Logarithmic concavity of the hyperbolic sine; the closed chord [u,2u]
supplies the small-exponent step in the first part of CKS Lemma 12. -/
private theorem concave_log_sinh : ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ => log (sinh t)) := by
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun x : ℝ => log (sinh x))
      (cosh t / sinh t) t := (hasDerivAt_sinh t).log (sinh_pos_iff.mpr ht).ne'
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi _)
    (f' := fun x => cosh x / sinh x) (f'' := fun x => -1 / sinh x ^ 2)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have hp : 0 < t := interior_subset ht
    have H := (hasDerivAt_cosh t).div (hasDerivAt_sinh t) (sinh_pos_iff.mpr hp).ne'
    convert H.hasDerivWithinAt using 1
    congr 1
    nlinarith [cosh_sq_sub_sinh_sq t]
  · intros; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

private theorem sinh_chord {q u : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2) (hu : 0 < u) :
    (2 * cosh u)^(q-1) * sinh u ≤ sinh (q*u) := by
  have hu' := sinh_pos_iff.mpr hu
  have hc : 0 < 2 * cosh u := by positivity
  have H := concave_log_sinh.2 (show u ∈ Set.Ioi 0 from hu)
    (show 2*u ∈ Set.Ioi 0 from by apply mul_pos _ hu; norm_num)
    (show 0 ≤ 2-q by linarith) (show 0 ≤ q-1 by linarith) (by ring)
  simp only [smul_eq_mul] at H
  rw [show (2-q)*u+(q-1)*(2*u) = q*u by ring, sinh_two_mul] at H
  rw [show 2*sinh u*cosh u = (2*cosh u)*sinh u by ring, log_mul hc.ne' hu'.ne'] at H
  apply (log_le_log_iff (mul_pos (rpow_pos_of_pos hc _) hu') (sinh_pos_iff.mpr (by positivity))).mp
  rw [log_mul (rpow_pos_of_pos hc _).ne' hu'.ne', log_rpow hc]
  linarith

private theorem cosh_comparison_small {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2) (t : ℝ) :
    2^q * ((cosh (t/q))^q-1) ≤ (2:ℝ)^2 * ((cosh (t/2))^2-1) := by
  have hq0 : 0 < q := by linarith
  wlog ht : 0 ≤ t generalizing t
  · simpa only [neg_div, cosh_neg] using this (-t) (by linarith)
  let F (x : ℝ) := 2*(cosh (q*x)-1)-2^q*((cosh x)^q-1)
  have hD (x : ℝ) : HasDerivAt F
      (2*(sinh (q*x)*q)-2^q*(q*(cosh x)^(q-1)*sinh x)) x := by
    have h := (((hasDerivAt_id x).const_mul q).cosh.sub_const 1).const_mul 2
    have k := (((hasDerivAt_cosh x).rpow_const (p := q) (Or.inl (cosh_pos _).ne')).sub_const 1).const_mul ((2:ℝ)^q)
    convert h.sub k using 1
    · rfl
    dsimp; ring
  have HM : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(hD x).deriv]
    have hx0 : 0 < x := by simpa using hx
    have k := sinh_chord hq hq' hx0
    rw [mul_rpow (by norm_num) (cosh_pos _).le, rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)] at k
    nlinarith [mul_le_mul_of_nonneg_right k hq0.le]
  have H := HM (le_rfl : (0:ℝ) ∈ Set.Ici 0)
    (show t/q ∈ Set.Ici 0 from div_nonneg ht hq0.le) (div_nonneg ht hq0.le)
  have hm : q * (t/q) = t := by field_simp
  simp [F, hm] at H
  have HC := cosh_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at HC
  nlinarith [cosh_sq_sub_sinh_sq (t/2)]

/-- The first inequality of Lemma 12, in the stronger form valid for every
s ≥ max(q,2) and every 1 ≤ q. Set s=2q/p in the paper. -/
theorem cosh_comparison {q s : ℝ} (hq : 1 ≤ q) (hs : 2 ≤ s) (hqs : q ≤ s) (t : ℝ) :
    2^q * ((cosh (t/q))^q-1) ≤ 2^s * ((cosh (t/s))^s-1) := by
  rcases le_total 2 q with h | h
  · exact cosh_comparison_large h hqs t
  · have H := cosh_comparison_large (q := 2) le_rfl hs t
    rw [rpow_two, rpow_two] at H
    exact (cosh_comparison_small hq h t).trans H


/-- The elementary divided-difference bound underlying the monotonicity along
a dissecting curve. Here z is the exponential coordinate exp(-v). -/
private theorem power_difference {z r : ℝ} (hz : 0 < z) (hz1 : z < 1) (hr : 1 ≤ r) :
    1 - z^(2*r) ≤ (1-z^2)*(1+z)^(2*(r-1)) := by
  have hz' : 0 < 1+z := by linarith
  have hgap : 0 ≤ 1-z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz1.le) hz.le]
  have hlog1 := Real.one_sub_inv_le_log_of_pos hz
  have hlog2 := Real.one_sub_inv_le_log_of_pos hz'
  have hlog1' : -z*log z ≤ 1-z := by
    have H := mul_le_mul_of_nonneg_left hlog1 hz.le
    field_simp at H
    linarith
  have hlog2' : z ≤ (1+z)*log (1+z) := by
    have H := mul_le_mul_of_nonneg_left hlog2 hz'.le
    field_simp at H
    linarith
  have hlog : -(z^2)*log z ≤ (1-z^2)*log (1+z) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog1' hz.le,
      mul_le_mul_of_nonneg_left hlog2' (sub_nonneg.mpr hz1.le)]
  have hr0 : 0 ≤ 2*(r-1) := by linarith
  have hA := Real.add_one_le_exp (log z * (2*(r-1)))
  have hB := Real.add_one_le_exp (log (1+z) * (2*(r-1)))
  have hzpow : z^(2*r) = z^2 * exp (log z * (2*(r-1))) := by
    rw [show 2*r = 2+2*(r-1) by ring, rpow_add hz, rpow_two, rpow_def_of_pos hz]
  rw [hzpow, rpow_def_of_pos hz']
  nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg z),
    mul_le_mul_of_nonneg_left hlog hr0, mul_le_mul_of_nonneg_left hB hgap]

private theorem sinh_dilation {r v : ℝ} (hr : 1 ≤ r) (hv : 0 < v) :
    sinh (r*v) ≤ sinh v * (2*(cosh v+1))^(r-1) := by
  let z := exp (-v)
  have hz : 0 < z := exp_pos _
  have hz1 : z < 1 := exp_lt_one_iff.mpr (by linarith)
  have H := power_difference hz hz1 hr
  have hz2 : z^2 = exp (-2*v) := by
    dsimp [z]; rw [sq, ← exp_add]; congr 1; ring
  have hz2r : z^(2*r) = exp (-2*(r*v)) := by
    dsimp [z]; rw [← exp_mul]; congr 1; ring
  have hsr (u : ℝ) : 2*sinh u = exp u*(1-exp (-2*u)) := by
    rw [sinh_eq, mul_sub, mul_one, ← exp_add, show u+-2*u = -u by ring]; ring
  have hcos : 2*(cosh v + 1) = exp v*(1+z)^2 := by
    rw [cosh_eq, add_sq, mul_add, mul_add, mul_one, hz2, ← exp_add]
    dsimp [z]
    have h1 : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [show v+-2*v = -v by ring]
    nlinarith
  have hprod : exp v ^ (r-1)*exp v = exp (r*v) := by
    rw [← exp_mul, ← exp_add]; congr 1; ring
  have hs : 0 < 1+z := by positivity
  have he : ((1+z)^2)^(r-1) = (1+z)^(2*(r-1)) := by
    rw [← rpow_natCast_mul hs.le]; norm_num
  rw [hcos, mul_rpow (exp_pos _).le (sq_nonneg _), he]
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]
  rw [hsr (r*v), ← mul_assoc 2 (sinh v), hsr v, ← hz2, ← hz2r]
  have H' := mul_le_mul_of_nonneg_left H (exp_pos (r*v)).le
  rw [← hprod] at H' ⊢
  linarith

/-- After removing the common positive exponential factor, the difference
between the right- and left-hand sides along a curve of fixed b is even and
increasing for v ≥ 0. Its minimum is attained on the anti-diagonal v=0. -/
theorem curve_minimum (r b v : ℝ) (hr : 1 ≤ r) :
    (2*(1+cosh b))^r-2 ≤ (2*(cosh v+cosh b))^r-2*cosh (r*v) := by
  wlog hv : 0 ≤ v generalizing v
  · simpa only [cosh_neg, mul_neg] using this (-v) (by linarith)
  let F (x : ℝ) := (2*(cosh x+cosh b))^r - 2*cosh (r*x)
  have hD (x : ℝ) : HasDerivAt F
      (2*r*((2*(cosh x+cosh b))^(r-1)*sinh x-sinh (r*x))) x := by
    have H := ((((hasDerivAt_cosh x).add_const (cosh b)).const_mul 2).rpow_const
      (p := r) (Or.inl (by dsimp; positivity))).sub
      ((((hasDerivAt_id x).const_mul r).cosh).const_mul 2)
    convert H using 1
    · rfl
    dsimp; ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
    intro x hx
    have hx0 : 0 < x := by simpa using hx
    rw [(hD x).deriv]
    have hs := sinh_dilation hr hx0
    have hc := Real.rpow_le_rpow (show 0 ≤ 2*(cosh x+1) by positivity)
      (show 2*(cosh x+1) ≤ 2*(cosh x+cosh b) by linarith [one_le_cosh b])
      (sub_nonneg.mpr hr)
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (hs.trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hc (sinh_nonneg_iff.mpr hx0.le))))
  have H := hm (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_rfl) hv hv
  simpa [F] using H

/-- Sharp four-point inequality for the symmetric exponential parametrization
(a,b)=(exp x,exp (-x)), (c,d)=(exp y,exp (-y)). -/
theorem fourPoint_exp (p q : ℝ) (hp : 0 < p) (hq : 1 ≤ q) (hr : 1 ≤ q/p)
    (hs : q ≤ 2*(q/p)) (hsharp : (2:ℝ)^(2*(q/p)) = 2^q+2) (x y : ℝ) :
    2*cosh (q*(x+y))+(2*cosh (x-y))^q ≤
      (2*(cosh (p*(x+y))+cosh (p*(x-y))))^(q/p) := by
  have hq0 : 0 < q := by linarith
  have hc := cosh_comparison hq (by linarith : 2 ≤ 2*(q/p)) hs (q*(x-y))
  rw [show q*(x-y)/q = x-y by field_simp,
    show q*(x-y)/(2*(q/p)) = p*(x-y)/2 by field_simp, hsharp] at hc
  have H := curve_minimum (q/p) (p*(x-y)) (p*(x+y)) hr
  rw [show q/p*(p*(x+y))=q*(x+y) by field_simp] at H
  have hdc : 2*(1+cosh (p*(x-y))) = (2*cosh (p*(x-y)/2))^2 := by
    have hc2 := cosh_two_mul (p*(x-y)/2)
    rw [show 2*(p*(x-y)/2) = p*(x-y) by ring] at hc2
    nlinarith [cosh_sq_sub_sinh_sq (p*(x-y)/2)]
  rw [hdc, ← rpow_natCast_mul (by positivity), Nat.cast_ofNat, mul_rpow (by norm_num) (cosh_pos _).le, hsharp] at H
  rw [mul_rpow (by norm_num) (cosh_pos _).le]
  linarith

end BinaryFourier.FourPoint
