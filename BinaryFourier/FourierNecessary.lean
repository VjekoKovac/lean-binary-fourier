module

public import BinaryFourier.FourierInfinity
public import BinaryFourier.GammaMoment
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! # The equal-coefficient necessary condition in Theorem 1
Specializing the all-dimensional assertion to the binary indicator in dimension one
recovers the sharp Gamma bound of §3.1. -/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace BinaryFourier

/-- Two coefficients on the integer lattice give the binomial Fourier polynomial on the circle. -/
theorem binary_indicator_synthesis (t : Torus 1) :
    synthesis (fun _ : Cube 1 => (1 : ℂ)) t = 1 + fourier (-1) (t 0) := by
  simp only [synthesis, one_mul, sum_single_coord, Fin.sum_univ_two, mFourier,
    ContinuousMap.coe_mk, Fin.prod_univ_one]
  norm_num [embed, Pi.neg_apply]

/-- The logarithmic necessary condition furnished by the constant binary vector.
This calculation applies for every finite `q ≥ 1`. -/
theorem synthesis_gamma_necessary {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hqt : q ≠ ⊤) (h : HasSynthesis p q) :
    Real.logb 2 (centralBinomial q.toReal) / q.toReal ≤ reciprocal p := by
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  have hq₀ := (zero_lt_one.trans_le hq).ne'
  have hr := ENNReal.toReal_pos hq₀ hqt
  have htest := h 1 (by decide) (fun _ => 1)
  rw [cubeNorm_one_indicator hp₀] at htest
  have hrhs : (2 : ℝ≥0∞) ^ reciprocal p ≠ ⊤ := by finiteness
  have hreal := ENNReal.toReal_mono hrhs htest
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hq₀ hqt
    (synthesis_continuous _).aestronglyMeasurable, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofNat] at hreal
  simp only [binary_indicator_synthesis] at hreal
  have hm : (∫ x : Torus 1, ‖1 + fourier (-1) (x 0)‖ ^ q.toReal ∂haar 1) =
      centralBinomial q.toReal := by
    rw [← binary_fourier_gamma_moment hr.le]
    apply integral_comp_eval (μ := fun _ : Fin 1 => AddCircle.haarAddCircle)
      (f := fun t : UnitAddCircle => ‖1 + fourier (-1) t‖ ^ q.toReal)
      (i := 0)
    exact ((continuous_const.add (fourier (-1)).continuous).norm.rpow_const
      (fun _ => Or.inr hr.le)).aestronglyMeasurable
  rw [hm] at hreal
  have hgamma : 0 < centralBinomial q.toReal := by
    unfold centralBinomial
    exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (sq_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)))
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos hgamma _) (Real.rpow_pos_of_pos (by norm_num) _)).mpr hreal
  rw [Real.logb_rpow_eq_mul_logb_of_pos hgamma, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  simpa [div_eq_inv_mul] using hlog

end BinaryFourier
