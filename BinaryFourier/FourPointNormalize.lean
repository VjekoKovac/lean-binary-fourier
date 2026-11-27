module
public import BinaryFourier.YoungTensor
public import BinaryFourier.FourPoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! # Removing the exponential parametrization

The positive pair (a,b) splits as a common scale times (exp x, exp (−x)).
The powered inequality is homogeneous in each input pair. Continuity extends
it to the closed nonnegative orthant, including the zero arrays.
-/

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology NNReal
namespace BinaryFourier.FourPoint

private def L (q a b c d : ℝ) : ℝ := (a*c)^q + (a*d+b*c)^q + (b*d)^q
private def R (p q a b c d : ℝ) : ℝ := ((a^p+b^p)*(c^p+d^p))^(q/p)

private theorem normalized {p q : ℝ} (H : ∀ x y : ℝ,
    2*cosh (q*(x+y))+(2*cosh (x-y))^q ≤
      (2*(cosh (p*(x+y))+cosh (p*(x-y))))^(q/p)) (x y : ℝ) :
    L q (exp x) (exp (-x)) (exp y) (exp (-y)) ≤
    R p q (exp x) (exp (-x)) (exp y) (exp (-y)) := by
  have ex (z t : ℝ) : (exp z)^t = exp (z*t) := (exp_mul z t).symm
  have addExp (z t : ℝ) : exp z * exp t = exp (z+t) := (exp_add _ _).symm
  have hc (s : ℝ) : exp s + exp (-s) = 2*cosh s := by rw [cosh_eq]; ring
  unfold L R
  rw [addExp x y, addExp x (-y), addExp (-x) y, addExp (-x) (-y),
    ex (x+y), ex (-x + -y)]
  simp only [ex, add_mul, neg_mul, mul_add, Real.cosh_eq] at H ⊢
  specialize H x y
  convert H using 1
  · ring_nf
  · congr 1
    ring_nf
    simp only [← Real.exp_add]
    ring_nf

private theorem scaled {p q : ℝ} (hp : 0 < p) {a b c d s t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : 0 < s) (ht : 0 < t) (H : L q a b c d ≤ R p q a b c d) :
    L q (s*a) (s*b) (t*c) (t*d) ≤ R p q (s*a) (s*b) (t*c) (t*d) := by
  have hL : L q (s*a) (s*b) (t*c) (t*d) = (s*t)^q * L q a b c d := by
    unfold L
    rw [show s*a*(t*c)=s*t*(a*c) by ring, show s*b*(t*d)=s*t*(b*d) by ring,
      show s*a*(t*d)+s*b*(t*c)=s*t*(a*d+b*c) by ring]
    rw [mul_rpow (mul_nonneg hs.le ht.le) (mul_nonneg ha hc),
      mul_rpow (mul_nonneg hs.le ht.le) (by positivity),
      mul_rpow (mul_nonneg hs.le ht.le) (mul_nonneg hb hd)]
    ring
  have hR : R p q (s*a) (s*b) (t*c) (t*d) = (s*t)^q * R p q a b c d := by
    unfold R
    rw [mul_rpow hs.le ha, mul_rpow hs.le hb, mul_rpow ht.le hc, mul_rpow ht.le hd,
      ← mul_add, ← mul_add]
    rw [show (s^p*(a^p+b^p))*(t^p*(c^p+d^p)) =
      (s^p*t^p)*((a^p+b^p)*(c^p+d^p)) by ring,
      ← mul_rpow hs.le ht.le,
      mul_rpow (rpow_nonneg (mul_nonneg hs.le ht.le) _) (by positivity),
      ← rpow_mul (mul_nonneg hs.le ht.le), show p*(q/p)=q by field_simp]
  rw [hL,hR]
  exact mul_le_mul_of_nonneg_left H (rpow_nonneg (mul_nonneg hs.le ht.le) _)

private theorem positive_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ s x : ℝ, 0 < s ∧ s * exp x = a ∧ s * exp (-x) = b := by
  refine ⟨exp ((log a+log b)/2), (log a-log b)/2, exp_pos _, ?_, ?_⟩
  · rw [← exp_add, show (log a+log b)/2+(log a-log b)/2 = log a by ring, exp_log ha]
  · rw [← exp_add, show (log a+log b)/2+ -((log a-log b)/2) = log b by ring, exp_log hb]

/-- Transfer a hyperbolic comparison to the four-point norm estimate, including zeros. -/
theorem fourPointBound_of_exp {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (H : ∀ x y : ℝ, 2*cosh (q*(x+y))+(2*cosh (x-y))^q ≤
      (2*(cosh (p*(x+y))+cosh (p*(x-y))))^(q/p)) :
    YoungTensor.FourPointBound p q := by
  have hpos {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
      L q a b c d ≤ R p q a b c d := by
    obtain ⟨s,x,hs,rfl,rfl⟩ := positive_pair ha hb
    obtain ⟨t,y,ht,rfl,rfl⟩ := positive_pair hc hd
    exact scaled hp (exp_pos _).le (exp_pos _).le (exp_pos _).le (exp_pos _).le
      hs ht (normalized H x y)
  apply YoungTensor.fourPointBound_iff.mpr
  intro a b c d
  have hL : Continuous (fun t : ℝ => L q (a+t) (b+t) (c+t) (d+t)) := by
    dsimp [L]; fun_prop (disch := positivity)
  have hR : Continuous (fun t : ℝ => R p q (a+t) (b+t) (c+t) (d+t)) := by
    dsimp [R]; fun_prop (disch := positivity)
  have h0 : L q a b c d ≤ R p q a b c d := by
    have h := le_of_tendsto_of_tendsto
      (hL.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 0) (s := Ioi 0)))
      (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun t (ht : 0<t) =>
        hpos (add_pos_of_nonneg_of_pos a.coe_nonneg ht) (add_pos_of_nonneg_of_pos b.coe_nonneg ht)
          (add_pos_of_nonneg_of_pos c.coe_nonneg ht) (add_pos_of_nonneg_of_pos d.coe_nonneg ht)))
    simpa using h
  have Hroot := rpow_le_rpow (show 0 ≤ L q a b c d by dsimp [L]; positivity)
    h0 (by positivity : 0 ≤ 1/q)
  unfold L R at Hroot
  rw [← rpow_mul (by positivity), show q/p*(1/q) = 1/p by field_simp,
    mul_rpow (x := (a:ℝ)^p+(b:ℝ)^p) (y := (c:ℝ)^p+(d:ℝ)^p) (by positivity) (by positivity)] at Hroot
  exact_mod_cast Hroot

/-- Lemma 8 at its critical exponent. The equality is the endpoint exponent equation. -/
theorem critical_fourPointBound (p q : ℝ) (hp : 0 < p) (hq : 1 ≤ q) (hr : 1 ≤ q/p)
    (hs : q ≤ 2*(q/p)) (hsharp : (2:ℝ)^(2*(q/p)) = 2^q+2) :
    YoungTensor.FourPointBound p q :=
  fourPointBound_of_exp hp (by linarith) (fourPoint_exp p q hp hq hr hs hsharp)

end BinaryFourier.FourPoint
