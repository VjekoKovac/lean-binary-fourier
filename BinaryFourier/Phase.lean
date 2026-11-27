module
public import BinaryFourier.TwoPointMoment
public import BinaryFourier.GammaMoment
public import BinaryFourier.FourierTensor
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! # Phase reduction and normalization for the two-point Fourier inequality

Translation on the circle removes the relative complex phase, as in §3.2 of
Crmarić–Kovač–Shiraki. After normalizing the larger coefficient the angular
integral is the radial moment from the scalar differential equation.
-/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped Interval ENNReal
namespace BinaryFourier

private def circleMoment (q : ℝ) (a b : ℂ) : ℝ :=
  ∫ t : UnitAddCircle, ‖a + b * fourier (-1) t‖ ^ q ∂AddCircle.haarAddCircle

private theorem char_arg (x : ℝ) : fourier (-1) (x : UnitAddCircle) =
    Complex.exp (((-(2 * π * x) : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem char_add (x y : UnitAddCircle) : fourier (-1) (x+y) =
    fourier (-1) x * fourier (-1) y := by simp [fourier_apply, AddCircle.toCircle_add]

private theorem real_linnorm_sq (a b : ℝ) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖(a:ℂ)+(b:ℂ)*w‖^2 = a^2 + 2*a*b*w.re + b^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq w, hw]
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_ofReal]
  ring

private theorem radial_circleMoment (q s : ℝ) : circleMoment q 1 s = (2*π)⁻¹ * TwoPoint.moment (q/2) s := by
  rw [circleMoment, AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  let F (x : ℝ) := TwoPoint.kernel s x ^ (q/2)
  calc
    _ = ∫ x in (0:ℝ)..1, F ((2*π)*x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x _
      change ‖(1 : ℂ) + (s : ℂ) * fourier (-1) (x : UnitAddCircle)‖ ^ q = _
      conv_lhs => rw [show q = (2:ℕ)*(q/2) by push_cast; ring]
      rw [Real.rpow_natCast_mul (norm_nonneg _)]
      have H := real_linnorm_sq 1 s (fourier (-1) (x : UnitAddCircle)) (by simp [fourier_apply])
      norm_num only [Complex.ofReal_one, one_pow, mul_one] at H
      rw [H, char_arg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      simp [F, TwoPoint.kernel]
    _ = _ := by rw [intervalIntegral.integral_comp_mul_left F (by positivity)]; simp [F, TwoPoint.moment]

/-- The endpoint condition for the scalar comparison is the exact central binomial moment. -/
theorem moment_one_eq_centralBinomial {q : ℝ} (hq : 0 ≤ q) :
    TwoPoint.moment (q/2) 1 = 2 * π * centralBinomial q := by
  have h := radial_circleMoment q 1
  have h' : circleMoment q 1 1 = centralBinomial q := by simpa [circleMoment] using binary_fourier_gamma_moment hq
  rw [Complex.ofReal_one, h'] at h
  field_simp at h
  linarith

private theorem circleMoment_symm (q a b : ℝ) : circleMoment q a b = circleMoment q b a := by
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hw : ‖fourier (-1) t‖ = 1 := by simp [fourier_apply]
  rw [real_linnorm_sq a b _ hw, real_linnorm_sq b a _ hw]
  ring

private theorem circleMoment_phase (q : ℝ) (a b : ℂ) :
    circleMoment q a b = circleMoment q ‖a‖ ‖b‖ := by
  let δ : ℝ := (a.arg-b.arg)/(2*π)
  let u := Complex.exp ((a.arg:ℂ)*Complex.I)
  have hphase : u * fourier (-1) (δ : UnitAddCircle) = Complex.exp ((b.arg:ℂ)*Complex.I) := by
    rw [char_arg, ← Complex.exp_add]
    congr 1
    dsimp [δ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]
    ring
  have hshift (t : UnitAddCircle) : a + b * fourier (-1) t = u *
      ((‖a‖:ℂ) + (‖b‖:ℂ)*fourier (-1) ((δ : UnitAddCircle)+t)) := by
    rw [char_add, mul_add, show u * (‖a‖:ℂ) = a by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I _]
    rw [show u*((‖b‖:ℂ)*(fourier (-1) (δ : UnitAddCircle)*fourier (-1) t)) =
      ((‖b‖:ℂ)*(u*fourier (-1) (δ : UnitAddCircle)))*fourier (-1) t by ring,
      hphase, Complex.norm_mul_exp_arg_mul_I]
  unfold circleMoment
  simp_rw [hshift, norm_mul, show ‖u‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  exact integral_add_left_eq_self (μ := AddCircle.haarAddCircle)
    (fun t : UnitAddCircle => ‖(‖a‖:ℂ) + (‖b‖:ℂ)*fourier (-1) t‖ ^ q) (δ : UnitAddCircle)

private theorem ordered_circleMoment_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ s ∈ Icc (0:ℝ) 1, TwoPoint.moment (q/2) s ≤ 2*π*(1+s^p)^(q/p))
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : circleMoment q a b ≤ (a^p + b^p)^(q/p) := by
  rcases eq_or_lt_of_le (hb.trans hba) with ha | ha
  · have H : b = 0 := by linarith
    subst a b
    simp [circleMoment, Real.zero_rpow hq.ne', Real.zero_rpow hp.ne', Real.zero_rpow (div_pos hq hp).ne']
  let s := b/a
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hb ha.le, (div_le_one ha).mpr hba⟩
  have hab : a * s = b := by dsimp [s]; field_simp
  have hmul (t : UnitAddCircle) : (a:ℂ)+(b:ℂ)*fourier (-1) t =
      (a:ℂ)*(1+(s:ℂ)*fourier (-1) t) := by
    rw [mul_add, mul_one, ← mul_assoc, ← Complex.ofReal_mul, hab]
  have scale : circleMoment q a b = a^q * circleMoment q 1 s := by
    unfold circleMoment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Real.mul_rpow ha.le (norm_nonneg _)]
  rw [scale, radial_circleMoment]
  calc
    _ ≤ a^q * ((2*π)⁻¹ * (2*π*(1+s^p)^(q/p))) := by gcongr; exact h s hs
    _ = a^q * (1+s^p)^(q/p) := by field_simp
    _ = (a^p + b^p)^(q/p) := by
      rw [show a^q = (a^p)^(q/p) by rw [← Real.rpow_mul ha.le]; congr 1; field_simp]
      rw [← Real.mul_rpow (by positivity) (by positivity [hs.1]), mul_add, mul_one,
        ← Real.mul_rpow ha.le hs.1, hab]

/-- The angular estimate for `0 ≤ s ≤ 1` implies the complex two-coefficient
inequality on the period-one circle with its Haar probability measure. -/
theorem complex_two_point_of_moment {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ s ∈ Icc (0:ℝ) 1, TwoPoint.moment (q/2) s ≤ 2*π*(1+s^p)^(q/p)) : FourierTwoPointBound p q := by
  intro a b
  have HH : circleMoment q a b ≤ (‖a‖^p + ‖b‖^p)^(q/p) := by
    rw [circleMoment_phase]
    rcases le_total ‖b‖ ‖a‖ with hab | hab
    · exact ordered_circleMoment_le hp hq h (norm_nonneg _) hab
    · rw [circleMoment_symm, add_comm]
      exact ordered_circleMoment_le hp hq h (norm_nonneg _) hab
  have H := ENNReal.ofReal_le_ofReal HH
  unfold circleMoment at H
  have hc : Continuous (fun t : UnitAddCircle => ‖a+b*fourier (-1) t‖ ^ q) :=
    (continuous_const.add (continuous_const.mul (fourier (-1)).continuous)).norm.rpow_const (fun _ => Or.inr hq.le)
  rw [ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)] at H
  have ha0 := Real.rpow_nonneg (norm_nonneg a) p
  have hb0 := Real.rpow_nonneg (norm_nonneg b) p
  rw [← ENNReal.ofReal_rpow_of_nonneg (add_nonneg ha0 hb0) (div_nonneg hq.le hp.le),
    ENNReal.ofReal_add ha0 hb0] at H
  simpa only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le] using H

end BinaryFourier
