module

public import BinaryFourier.Definitions
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# The one-dimensional equal-coefficient Fourier test

Section 3.1 of Crmarić–Kovač–Shiraki evaluates the moment of the binary
Fourier polynomial with coefficients (1,1). The change of variables
`y = sin(x)^2` identifies the cosine integral with Euler's beta integral.
The beta–gamma identity and duplication formula are from mathlib.
-/

@[expose] public section

noncomputable section
open Real Set MeasureTheory
open scoped Interval

namespace BinaryFourier

private theorem beta_integral_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0:ℝ)..1, x ^ (a - 1) * (1-x) ^ (b-1)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a+b) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  calc
    _ = Complex.betaIntegral (a : ℂ) (b : ℂ) := by
      unfold Complex.betaIntegral
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      change ((x ^ (a - 1) * (1-x) ^ (b-1) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
        Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
      push_cast
      rfl
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb, ← Complex.ofReal_add,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      push_cast
      rfl

/-- The cosine integral for every real exponent q > −1. -/
theorem cosine_moment_gamma {q : ℝ} (hq : -1 < q) :
    2 * (∫ x in (0:ℝ)..(π/2), (cos x) ^ q) =
      √π * Real.Gamma ((q+1)/2) / Real.Gamma (q/2+1) := by
  let f (x : ℝ) := sin x ^ 2
  let g (y : ℝ) := y ^ ((1:ℝ)/2-1) * (1-y)^((q+1)/2-1)
  have hpi : (0:ℝ) < π/2 := by positivity
  have D (x : ℝ) : HasDerivAt f (2 * sin x * cos x) x := by
    simpa [f, Pi.pow_def] using (Real.hasDerivAt_sin x).pow 2
  have trigo {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (π/2)) : 0 < sin x ∧ 0 < cos x :=
    ⟨sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2]),
      cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩⟩
  have changeVar := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := π/2) (f := f) (g := g) (f' := fun x => 2 * sin x * cos x)
    (by dsimp [f]; fun_prop)
    (fun x _ => D x)
    (by
      intro x hx
      rw [min_eq_left hpi.le, max_eq_right hpi.le] at hx
      obtain ⟨hs,hc⟩ := trigo hx
      positivity)
  have beta := beta_integral_real (a := 1/2) (b := (q+1)/2) (by norm_num) (by linarith)
  rw [show (1:ℝ)/2+(q+1)/2 = q/2+1 by ring, Real.Gamma_one_half_eq] at beta
  rw [show f 0 = 0 by simp [f], show f (π/2) = 1 by simp [f] ] at changeVar
  rw [← beta, ← changeVar, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hpi.le
  intro x hx
  obtain ⟨hs,hc⟩ := trigo hx
  simp only [Function.comp_apply, f, g]
  rw [show 1 - sin x ^ 2 = cos x ^ 2 by linarith [sin_sq_add_cos_sq x],
    ← Real.rpow_natCast_mul hs.le, ← Real.rpow_natCast_mul hc.le]
  norm_num only [Nat.cast_ofNat]
  rw [Real.rpow_neg_one,
      show 2 * ((q+1)/2-1) = q-1 by ring,
      Real.rpow_sub_one hc.ne']
  field_simp

/-- The normalized integral appearing after reduction to a quarter circle. -/
theorem normalized_cosine_moment {q : ℝ} (hq : -1 < q) :
    (2:ℝ)^q * (2 / π) * (∫ x in (0:ℝ)..(π/2), (cos x)^q) = centralBinomial q := by
  have h := cosine_moment_gamma hq
  have dup := Real.Gamma_mul_Gamma_add_half ((q+1)/2)
  rw [show (q+1)/2 + 1/2 = q/2+1 by ring, show 2*((q+1)/2) = q+1 by ring,
    show 1-(q+1) = -q by ring, Real.rpow_neg (by norm_num)] at dup
  have hgam : Real.Gamma (q/2+1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpow : (2:ℝ)^q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
  have hroot := Real.sq_sqrt Real.pi_pos.le
  unfold centralBinomial
  generalize Real.Gamma (q/2+1) = B at *
  generalize Real.Gamma ((q+1)/2) = A at *
  generalize Real.Gamma (q+1) = C at *
  generalize (2:ℝ)^q = P at *
  field_simp [hgam] at h
  field_simp [hpow] at dup
  field_simp [Real.pi_ne_zero, hgam]
  linear_combination P * B * h + Real.sqrt π * dup + C * hroot

private theorem norm_binary_polynomial (x : ℝ) :
    ‖1 + fourier (-1) (x : UnitAddCircle)‖ = 2 * |cos (π*x)| := by
  rw [fourier_coe_apply]
  let θ := π*x
  have he : (1 : ℂ) + Complex.exp (2 * ↑π * Complex.I * ↑(-1:ℤ) * ↑x / ↑(1:ℝ)) =
      Complex.exp (-(θ:ℂ)*Complex.I) * (2 * ↑(cos θ)) := by
    rw [Complex.ofReal_cos, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [show -(θ:ℂ)*Complex.I+θ*Complex.I = 0 by ring, Complex.exp_zero]
    congr 2
    dsimp [θ]
    push_cast
    ring
  rw [he, Complex.norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num [θ]

/-- Section 3.1. The q-th moment of the one-dimensional two-point test,
with the period-one Haar probability normalization. -/
theorem binary_fourier_gamma_moment {q : ℝ} (hq : 0 ≤ q) :
    (∫ t : UnitAddCircle, ‖1 + fourier (-1) t‖ ^ q ∂AddCircle.haarAddCircle) =
      centralBinomial q := by
  rw [AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  rw [← UnitAddCircle.intervalIntegral_preimage (-(1/2:ℝ))]
  rw [show -(1/2:ℝ)+1 = 1/2 by ring]
  let h (t : ℝ) := cos t ^ q
  have hc : Continuous h := continuous_cos.rpow_const fun _ => Or.inr hq
  have he : (∫ x in -(π/2)..(0:ℝ), h x) = ∫ x in (0:ℝ)..(π/2), h x := by
    simpa [h] using (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := π/2) h).symm
  calc
    _ = ∫ x in -(1/2:ℝ)..(1/2), (2:ℝ)^q * h (π*x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      change ‖(1:ℂ) + fourier (-1) (x : UnitAddCircle)‖ ^ q = _
      rw [norm_binary_polynomial, abs_of_nonneg, Real.mul_rpow (by norm_num)]
      all_goals
        apply cos_nonneg_of_mem_Icc
        constructor <;> nlinarith [mul_lt_mul_of_pos_left hx.1 pi_pos,
          mul_lt_mul_of_pos_left hx.2 pi_pos]
    _ = (2:ℝ)^q * (2 / π) * (∫ x in (0:ℝ)..(π/2), (cos x)^q) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left h pi_ne_zero,
        show π * -(1/2) = -(π/2) by ring, show π * (1/2) = π/2 by ring,
        ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _), he, smul_eq_mul]
      dsimp [h]
      ring
    _ = _ := normalized_cosine_moment (by linarith)

end BinaryFourier
