module

public import BinaryFourier.FourPointNormalize
public import BinaryFourier.YoungEndpoints
import Mathlib.Tactic

/-!
# Sharp equal-exponent Young convolution inequality

Theorem 6 of Crmarić–Kovač–Shiraki. The necessity test is the convolution
of two interval indicators in dimension one. For a finite output exponent the
critical four-point bound tensorizes and the counting norms are monotone in
the input exponent. For an infinite output exponent one uses Cauchy–Schwarz
on each convolution fiber.
-/

@[expose] public section
noncomputable section
namespace BinaryFourier

open scoped ENNReal
open Real

/-- Lemma 8 with the critical input exponent explicitly substituted, including q=1. -/
theorem young_critical_fourPoint {q : ℝ} (hq : 1 ≤ q) :
    YoungTensor.FourPointBound (2*q/Real.logb 2 ((2:ℝ)^q+2)) q := by
  let s := Real.logb 2 ((2:ℝ)^q+2)
  have hq0 : 0 < q := by linarith
  have htwo : (1:ℝ) < 2 := by norm_num
  have hstar : (2:ℝ)^s = 2^q+2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hpow : 2 ≤ (2:ℝ)^q := by
    simpa using Real.rpow_le_rpow_of_exponent_le htwo.le hq
  have hs : 2 ≤ s := by
    apply (Real.rpow_le_rpow_left_iff htwo).mp
    rw [hstar, Real.rpow_two]
    linarith
  have hs0 : 0 < s := by linarith
  have hqs : q ≤ s := by
    apply (Real.rpow_le_rpow_left_iff htwo).mp
    rw [hstar]; linarith
  have heq : 2*(q/(2*q/s)) = s := by field_simp
  apply FourPoint.critical_fourPointBound _ q (div_pos (by positivity) hs0) hq
  · linarith [heq]
  · rwa [heq]
  · rwa [heq]

/-- Theorem 6 of arXiv:2507.01359v1, for all p,q in the closed extended
exponent interval [1,∞], with numerical constant one in every dimension. -/
theorem young_characterization (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    HasYoung p q ↔ youngRange p q := by
  by_cases htop : q = ⊤
  · subst q; exact young_top_iff hp
  refine ⟨hasYoung_imp_youngRange hp hq, ?_⟩
  have hqr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq
  exact YoungTensor.hasYoung_of_sharpFourPoint hp hq htop (young_critical_fourPoint hqr)

end BinaryFourier
