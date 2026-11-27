module

public import BinaryFourier.GammaMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The critical Hausdorff–Young exponent
The strict bounds needed in §4 follow directly from the quarter-circle
integral in §3.1. We use the strict power-mean inequality at the lower
end and pointwise comparison of cosine powers at the upper end. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace BinaryFourier

/-- Strict moment bounds for the generalized central binomial coefficient. -/
theorem centralBinomial_bounds {q : ℝ} (hq : 2 < q) :
    (2 : ℝ) ^ (q/2) < centralBinomial q ∧ centralBinomial q < (2 : ℝ) ^ (q-1) := by
  let s := q/2
  have hs : 1 < s := by dsimp [s]; linarith
  have hπ : 0 < π/2 := by positivity
  have hcos {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (π/2)) : 0 ≤ cos x :=
    cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
  have cont := (continuous_cos.rpow_const fun _ => Or.inr (by linarith : 0 ≤ q))
  have I2 : (∫ x in (0:ℝ)..(π/2), cos x ^ 2) = π/4 := by
    rw [integral_cos_sq]; simp; ring
  have upper : (∫ x in (0:ℝ)..(π/2), cos x ^ q) < π/4 := by
    rw [← I2]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hπ
      cont.continuousOn (continuous_cos.pow 2).continuousOn
    · intro x hx
      change cos x ^ q ≤ cos x ^ 2
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' (hcos hx) (cos_le_one x) (by norm_num) hq.le
    · refine ⟨π/3, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
      change cos (π/3) ^ q < cos (π/3) ^ 2
      rw [cos_pi_div_three, ← Real.rpow_two]
      exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hq
  have lower : π/2 < (2:ℝ)^s * ∫ x in (0:ℝ)..(π/2), cos x ^ q := by
    let L := fun x : ℝ => 1 + s*(2*cos x^2 - 1)
    have LC : Continuous L := by dsimp [L]; fun_prop
    have LI : (∫ x in (0:ℝ)..(π/2), L x) = π/2 := by
      dsimp only [L]
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, I2]
      simp [smul_eq_mul]
      ring_nf
      simp
    conv_lhs => rw [← LI]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hπ
      LC.continuousOn (continuous_const.mul cont).continuousOn
    · intro x hx
      have H := one_add_mul_self_le_rpow_one_add (s := 2*cos x^2-1)
        (by nlinarith [sq_nonneg (cos x)]) hs.le
      rw [show 1+(2*cos x^2-1) = 2*cos x^2 by ring, Real.mul_rpow (by norm_num) (sq_nonneg _),
        ← Real.rpow_natCast_mul (hcos hx), Nat.cast_ofNat, show (2:ℝ)*s=q by dsimp [s]; ring] at H
      simpa [L, mul_comm] using H
    · refine ⟨π/2, ⟨hπ.le,le_rfl⟩,?_⟩
      simp [L, Real.zero_rpow (by linarith : q ≠ 0)]
      linarith
  have T : 0 < (2:ℝ)^s := by positivity
  have he : (2:ℝ)^q = (2:ℝ)^s * (2:ℝ)^s := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [s]; ring
  have halfpow : (2:ℝ)^(q-1) = (2:ℝ)^q / 2 := Real.rpow_sub_one (by norm_num) q
  rw [← normalized_cosine_moment (by linarith : -1 < q), halfpow]
  constructor
  · change (2:ℝ)^s < _
    rw [he]
    field_simp [pi_pos.ne']
    nlinarith [mul_lt_mul_of_pos_left lower T]
  · field_simp [pi_pos.ne']
    nlinarith [mul_lt_mul_of_pos_left upper (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) q)]

/-- At the critical finite exponent the strict inequalities used in the ODE proof. -/
theorem critical_fourier_exponent {q : ℝ} (hq : 2 < q) :
    let p := q / Real.logb 2 (centralBinomial q)
    1 < p ∧ p < 2 ∧ 1/p + 1/q < 1 ∧ q/p = Real.logb 2 (centralBinomial q) := by
  obtain ⟨hl,hu⟩ := centralBinomial_bounds hq
  have hC := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (q/2)).trans hl
  have L := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity) hl
  have U := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) hC hu
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at L U
  dsimp only
  let b := Real.logb 2 (centralBinomial q)
  change q/2 < b at L
  change b < q-1 at U
  have hb : 0 < b := by linarith
  have hq0 : 0 < q := by linarith
  change 1 < q/b ∧ q/b < 2 ∧ 1/(q/b)+1/q < 1 ∧ q/(q/b) = b
  refine ⟨(lt_div_iff₀ hb).mpr (by linarith), (div_lt_iff₀ hb).mpr (by linarith), ?_, ?_⟩
  · rw [one_div_div, ← add_div, div_lt_iff₀ hq0]
    linarith
  · field_simp

end BinaryFourier
