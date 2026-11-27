module

public import BinaryFourier.FiniteNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.Tactic

/-!
# Fourier estimates on the binary cube

We use Mathlib's orthonormal system of Fourier monomials on the unit torus.
The Haar probability measure here agrees definitionally with the normalization in
`Mathlib.Analysis.Fourier.AddCircleMulti`.
-/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace BinaryFourier

attribute [local instance] instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance (d : ℕ) : IsProbabilityMeasure (haar d) :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure (Torus d)))

private theorem char_eNorm {d} (n : Fin d → ℤ) (t : Torus d) : ‖mFourier n t‖ₑ = 1 := by
  rw [← ofReal_norm]
  simp [mFourier, fourier_apply, norm_prod]

theorem synthesis_continuous {d} (f : Cube d → ℂ) : Continuous (synthesis f) := by
  unfold synthesis
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (mFourier _).continuous

/-- The triangle inequality on the torus yields the entire edge `p = 1` of (i). -/
theorem synthesis_one (q : ℝ≥0∞) : HasSynthesis 1 q := by
  intro d _ f
  rw [cubeNorm, eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable f).aestronglyMeasurable,
    lintegral_count, tsum_fintype]
  have h (t : Torus d) : ‖synthesis f t‖ₑ ≤ ∑ x, ‖f x‖ₑ := by
    simpa [synthesis, char_eNorm] using eNorm_sum_le Finset.univ
      (fun x => f x * mFourier (-(embed x)) t)
  simpa [smul_eq_mul] using
    (eLpNorm_le_of_ae_eNorm_bound (p := q) (synthesis_continuous f).aestronglyMeasurable
      (ae_of_all (haar d) h))

/-- Each Fourier coefficient is bounded by the integral of the absolute value. -/
theorem restriction_coefficient_le {d} (g : Torus d → ℂ)
    (hg : AEStronglyMeasurable g (haar d)) (x : Cube d) :
    ‖restriction g x‖ₑ ≤ eLpNorm g 1 (haar d) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hg]
  unfold restriction mFourierCoeff
  change ‖∫ t, mFourier (-(embed x)) t * g t ∂haar d‖ₑ ≤ _
  simpa [smul_eq_mul, char_eNorm] using
    (eNorm_integral_le_lintegral_eNorm (μ := haar d) (fun t => mFourier (-(embed x)) t * g t))

/-- The restriction form of the `p = 1` edge, with arbitrary conjugate input exponent. -/
theorem restriction_one (q : ℝ≥0∞) : HasRestriction 1 q := by
  intro d _ g hg
  have hm := (measurable_of_countable (restriction g)).aestronglyMeasurable (μ := Measure.count)
  have hq : 1 ≤ conjugateExp q := le_self_add
  have h1 : conjugateExp 1 = ⊤ := by simp [conjugateExp, ENNReal.conjExponent]
  rw [cubeNorm, h1, eLpNorm_exponent_top hm, eLpNormEssSup_count]
  exact iSup_le fun x => (restriction_coefficient_le g hg.aestronglyMeasurable x).trans
    (eLpNorm_le_eLpNorm_of_exponent_le hq)

theorem embed_injective {d} : Function.Injective (@embed d) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi : ((x i).val : ℤ) = (y i).val := congrFun h i
  exact_mod_cast hi

private def polynomial {d} (f : Cube d → ℂ) : C(Torus d, ℂ) :=
  ∑ x, f x • mFourier (-(embed x))

private theorem polynomial_apply {d} (f : Cube d → ℂ) (t : Torus d) :
    polynomial f t = synthesis f t := by
  simp [polynomial, synthesis, ContinuousMap.sum_apply, smul_eq_mul]

/-- Pythagoras for the binary frequencies, in the Hilbert norm. -/
private theorem synthesis_norm_sq {d} (f : Cube d → ℂ) :
    ‖ContinuousMap.toLp 2 (haar d) ℂ (polynomial f)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  have hon := (orthonormal_mFourier (d := Fin d)).comp (fun x : Cube d => -(embed x))
    (neg_injective.comp embed_injective)
  have h := congrArg Complex.re (hon.inner_sum f f Finset.univ)
  rw [inner_self_eq_norm_sq_to_K] at h
  change ‖ContinuousMap.toLp 2 volume ℂ (polynomial f)‖ ^ 2 = _
  simpa [polynomial, map_sum, Function.comp_def, mFourierLp, Complex.re_sum, Complex.normSq_apply,
    ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using h

private theorem cubeNorm_two_sq {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℂ) :
    (cubeNorm 2 f) ^ 2 = ∑ x, ‖f x‖ₑ ^ 2 := by
  rw [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (measurable_of_countable f).aestronglyMeasurable, lintegral_count, tsum_fintype,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Parseval's identity for the finite binary Fourier polynomial, with counting measure
on the coefficients and Haar probability measure on the torus. -/
theorem synthesis_parseval {d} (f : Cube d → ℂ) :
    eLpNorm (synthesis f) 2 (haar d) = cubeNorm 2 f := by
  let P := ContinuousMap.toLp 2 (haar d) ℂ (polynomial f)
  have hP : eLpNorm (synthesis f) 2 (haar d) = ‖P‖ₑ := by
    rw [Lp.eNorm_def]
    apply eLpNorm_congr_ae
    exact (ContinuousMap.coeFn_toLp (haar d) (polynomial f)).symm.mono
      fun t h => (polynomial_apply f t).symm.trans h
  have h := congrArg ENNReal.ofReal (synthesis_norm_sq f)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)] at h
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h
  rw [hP]
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0 : ℝ) < 2)).injective
  change _ ^ (2 : ℝ) = _ ^ (2 : ℝ)
  rw [ENNReal.rpow_two, ENNReal.rpow_two, cubeNorm_two_sq]; exact h

/-- On a probability space the output norm decreases when the exponent decreases. -/
theorem synthesis_two_of_le_two (q : ℝ≥0∞) (hq : q ≤ 2) : HasSynthesis 2 q := by
  intro d _ f
  exact (eLpNorm_le_eLpNorm_of_exponent_le hq).trans_eq (synthesis_parseval f)

private theorem restriction_ae_eq {d} {g h : Torus d → ℂ} (hgh : g =ᵐ[haar d] h) :
    restriction g = restriction h := by
  funext x
  unfold restriction mFourierCoeff
  apply integral_congr_ae
  change ∀ᵐ t ∂haar d, _ = _
  filter_upwards [hgh] with t ht using congrArg (fun z => mFourier (-(embed x)) t • z) ht

/-- Restricted Bessel inequality, including all binary frequencies in each dimension. -/
theorem restriction_bessel {d} (g : Torus d → ℂ) (hg : MemLp g 2 (haar d)) :
    cubeNorm 2 (restriction g) ≤ eLpNorm g 2 (haar d) := by
  change MemLp g 2 (volume : Measure (Torus d)) at hg
  change _ ≤ eLpNorm g 2 volume
  let G : Lp ℂ 2 (volume : Measure (Torus d)) := hg.toLp g
  have hon := (orthonormal_mFourier (d := Fin d)).comp (fun x : Cube d => embed x) embed_injective
  have h := hon.sum_inner_products_le (s := Finset.univ) G
  have hcoeff (x : Cube d) :
      inner ℂ (mFourierLp 2 (embed x)) G = restriction g x := by
    calc
      _ = mFourierBasis.repr G (embed x) := by rw [HilbertBasis.repr_apply_apply, coe_mFourierBasis]
      _ = restriction G x := mFourierBasis_repr G _
      _ = restriction g x := congrFun (restriction_ae_eq hg.coeFn_toLp) x
  simp only [Function.comp_apply, hcoeff] at h
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)] at he
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at he
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_ofNat, ENNReal.rpow_ofNat, cubeNorm_two_sq, ← Lp.eNorm_toLp hg]
  exact he

/-- The full lower strip in the synthesis sufficiency direction of Theorem 1. -/
theorem synthesis_of_le_two {p q : ℝ≥0∞} (hp : 0 < p) (hp₂ : p ≤ 2) (hq₂ : q ≤ 2) :
    HasSynthesis p q := by
  intro d hd f
  exact (synthesis_two_of_le_two q hq₂ d hd f).trans (cubeNorm_antitone hp hp₂ f)

private theorem two_le_conjugateExp {p : ℝ≥0∞} (hp₂ : p ≤ 2) : 2 ≤ conjugateExp p := by
  have h : p - 1 ≤ (1 : ℝ≥0∞) := tsub_le_iff_right.mpr (by simpa [one_add_one_eq_two] using hp₂)
  calc
    (2 : ℝ≥0∞) = 1 + (1 : ℝ≥0∞)⁻¹ := by norm_num
    _ ≤ conjugateExp p := add_le_add le_rfl (ENNReal.inv_le_inv.mpr h)

/-- The corresponding entire lower strip for restriction, by Bessel and norm comparison. -/
theorem restriction_of_le_two {p q : ℝ≥0∞} (hp₂ : p ≤ 2) (hq₂ : q ≤ 2) :
    HasRestriction p q := by
  intro d _ g hg
  exact (cubeNorm_antitone (by norm_num : (0 : ℝ≥0∞) < 2) (two_le_conjugateExp hp₂) _).trans
    ((restriction_bessel g (hg.mono_exponent (two_le_conjugateExp hq₂))).trans
      (eLpNorm_le_eLpNorm_of_exponent_le (two_le_conjugateExp hq₂)))

end BinaryFourier
