module

public import BinaryFourier.FiniteNorm
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-! # The small-coefficient obstruction (§3.1)
An exact quadratic lower bound replaces the uniform Taylor remainder. -/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
namespace BinaryFourier

attribute [local instance] instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance (d : ℕ) : IsProbabilityMeasure (haar d) :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure (Torus d)))

private theorem char_mean_re {d} (n : Fin d → ℤ) (hn : n ≠ 0) :
    ∫ t, (mFourier n t).re ∂haar d = 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) (0 : Fin d → ℤ) n
  simp only [mFourierLp, ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply,
    map_one, mul_one, ite_eq_right (Ne.symm hn)] at h
  change ∫ t, RCLike.re (mFourier n t) ∂volume = 0
  rw [integral_re ((mFourier n).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), h]
  rfl

private theorem unit_perturb (z : ℂ) (hz : ‖z‖ = 1) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) :
    1 + e * z.re + e ^ 2 / 8 * (1 - (z*z).re) ≤ ‖1 + (e : ℂ)*z‖ := by
  let w : ℂ := 1 + (e : ℂ)*z
  have hsub := sub_nonneg.mpr (Complex.re_le_norm w)
  have hup : ‖w‖ ≤ 2 := by
    calc ‖w‖ ≤ ‖(1:ℂ)‖ + ‖(e:ℂ)*z‖ := norm_add_le _ _
         _ ≤ 2 := by simp [hz, abs_of_nonneg he]; linarith
  have hw := Complex.sq_norm_sub_sq_re w
  have hz2 := Complex.sq_norm_sub_sq_re z
  rw [hz] at hz2
  have hre : w.re = 1 + e*z.re := by simp [w]
  have him : w.im = e*z.im := by simp [w]
  rw [← hre, Complex.mul_re]
  rw [him] at hw
  have hpos := mul_nonneg hsub (show 0 ≤ 4 - (‖w‖ + w.re) by linarith)
  nlinarith [congrArg (fun v : ℝ => e^2 * v) hz2]

def perturbData (e : ℝ) (x : Cube 1) : ℂ := if x 0 = 0 then 1 else e

private def negOne : Fin 1 → ℤ := fun _ => -1

private theorem data_synthesis (e : ℝ) (t : Torus 1) :
    synthesis (perturbData e) t = 1 + (e : ℂ) * mFourier negOne t := by
  let F (x : Cube 1) := perturbData e x * mFourier (-(embed x)) t
  have h : ∑ x, F x = ∑ k : Fin 2, F (fun _ => k) := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
    intro x
    congr 1
    funext i
    exact congrArg x (Subsingleton.elim _ _)
  change ∑ x, F x = _
  rw [h, Fin.sum_univ_two]
  have h0 : -embed (d := 1) (fun _ => 0) = 0 := rfl
  have h1 : -embed (d := 1) (fun _ => 1) = negOne := rfl
  simp [F, perturbData, h0, h1, mFourier_zero]

/-- The perturbation in §3.1 has L¹ norm at least 1+ε²/8 on the whole unit interval. -/
theorem perturbation_lower {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    ENNReal.ofReal (1 + e^2/8) ≤ eLpNorm (synthesis (perturbData e)) 1 (haar 1) := by
  let n := negOne
  have cont (m : Fin 1 → ℤ) : Continuous (fun t => (mFourier m t).re) :=
    Complex.continuous_re.comp (mFourier m).continuous
  have integ {F : Torus 1 → ℝ} (h : Continuous F) : Integrable F (haar 1) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c : Continuous (synthesis (perturbData e)) := by
    simp_rw [show synthesis (perturbData e) = _ from funext (data_synthesis e)]
    exact continuous_const.add (continuous_const.mul (mFourier _).continuous)
  have hm : n ≠ 0 := fun h => by have := congrFun h 0; norm_num [n,negOne] at this
  have hm2 : n+n ≠ 0 := fun h => by have := congrFun h 0; norm_num [n,negOne] at this
  have hpoint (t : Torus 1) :
      1 + e*(mFourier n t).re + e^2/8*(1 - (mFourier (n+n) t).re)
        ≤ ‖synthesis (perturbData e) t‖ := by
    rw [data_synthesis, mFourier_add]
    apply unit_perturb _ _ _ he he1
    simp [mFourier, fourier_apply]
  have hI := integral_mono (μ := haar 1)
    (integ ((continuous_const.add (continuous_const.mul (cont n))).add
      (continuous_const.mul (continuous_const.sub (cont (n+n))))))
    (integ c.norm) hpoint
  change (∫ t, 1 + e*(mFourier n t).re + (e^2/8)*(1-(mFourier (n+n) t).re) ∂haar 1) ≤ _ at hI
  rw [integral_add (f := fun t => 1 + e*(mFourier n t).re)
      (g := fun t => e^2/8*(1 - (mFourier (n+n) t).re)) (integ (by fun_prop)) (integ (by fun_prop)),
    integral_add (f := fun _ => 1) (g := fun t => e*(mFourier n t).re)
      (integrable_const _) (integ (by fun_prop)),
    integral_const_mul, integral_const_mul,
    integral_sub (f := fun _ => 1) (g := fun t => (mFourier (n+n) t).re)
      (integrable_const _) (integ (cont (n+n))), char_mean_re n hm,
    char_mean_re _ hm2] at hI
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero, sub_zero, mul_one] at hI
  rw [eLpNorm_one_eq_lintegral_eNorm c.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  exact ENNReal.ofReal_le_ofReal hI

private theorem data_norm {r : ℝ≥0} (hr : 1 ≤ r) {e : ℝ} (he : 0 ≤ e) :
    (cubeNorm r (perturbData e)).toReal = (1 + e ^ (r : ℝ)) ^ (1 / (r : ℝ)) := by
  rw [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast (zero_lt_one.trans_le hr).ne')
    ENNReal.coe_ne_top (by fun_prop), lintegral_count, tsum_fintype]
  let F (x : Cube 1) := ‖perturbData e x‖ₑ ^ (r : ℝ)
  have h : ∑ x, F x = ∑ i : Fin 2, F (fun _ => i) := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
    intro x
    congr 1
    funext i
    exact congrArg x (Subsingleton.elim _ _)
  change ((∑ x, F x) ^ (1 / (r : ℝ)) : ℝ≥0∞).toReal = _
  rw [h, Fin.sum_univ_two]
  simp [F, perturbData, ← ENNReal.toReal_rpow, ENNReal.toReal_add, abs_of_nonneg he,
    eNorm_ne_top]

/-- Section 3.1: the binary synthesis bound in any output exponent at least one
forces the input exponent to be at most two, including the endpoint p=∞. -/
theorem synthesis_imp_le_two {p q : ℝ≥0∞} (hq : 1 ≤ q) (h : HasSynthesis p q) : p ≤ 2 := by
  by_contra! hbad
  obtain ⟨r,hr,hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbad
  have hr2 : 2 < (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ≥0) ≤ r := by exact_mod_cast (by linarith : (1 : ℝ) ≤ r)
  let e : ℝ := (1/16 : ℝ) ^ (1 / ((r : ℝ) - 2))
  have he : 0 < e := Real.rpow_pos_of_pos (by norm_num) _
  have he1 : e ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have epow : e ^ (r : ℝ) = e^2/16 := by
    calc
      _ = e ^ ((r : ℝ)-2) * e^(2 : ℝ) := by rw [← Real.rpow_add he]; ring_nf
      _ = e^2/16 := by
        have hval : e ^ ((r : ℝ)-2) = 1/16 := by
          dsimp [e]
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
        rw [hval, Real.rpow_two]
        ring
  let f := perturbData e
  have hle : ENNReal.ofReal (1 + e^2/8) ≤ cubeNorm r f :=
    (perturbation_lower he.le he1).trans <| (eLpNorm_le_eLpNorm_of_exponent_le hq).trans <|
      (h 1 (by decide) f).trans (cubeNorm_antitone (lt_trans (by norm_num) hr) hrp.le f)
  have hfin : cubeNorm r f ≠ ⊤ :=
    (eLpNorm_count_lt_top_of_lt (p := (r : ℝ≥0∞)) (f := f) (fun _ => eNorm_lt_top)).ne
  have h' := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_ofReal (by positivity), show (cubeNorm r f).toReal = _ from data_norm hr1 he.le] at h'
  have hbase : 1 ≤ 1 + e ^ (r : ℝ) := le_add_of_nonneg_right (Real.rpow_nonneg he.le _)
  have hpow := Real.rpow_le_rpow_of_exponent_le hbase (show 1 / (r : ℝ) ≤ 1 by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < r)]; linarith)
  rw [Real.rpow_one, epow] at hpow
  rw [epow] at h'
  nlinarith [sq_pos_of_pos he]

end BinaryFourier
