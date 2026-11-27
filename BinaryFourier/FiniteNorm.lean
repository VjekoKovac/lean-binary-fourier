module

public import BinaryFourier.Definitions
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

/-! Monotonicity of the unnormalized finite counting norms in the exponent. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace BinaryFourier

private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {r : ℝ} (hr : 1 ≤ r) : ∑ i ∈ s, a i ^ r ≤ (∑ i ∈ s, a i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)]
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hr)

/-- With counting measure, increasing a positive exponent decreases the finite norm.
The larger exponent may be infinity. -/
theorem cubeNorm_antitone {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (f : α → ℂ) :
    cubeNorm q f ≤ cubeNorm p f := by
  have hm := (measurable_of_countable f).aestronglyMeasurable (μ := Measure.count)
  by_cases hq : q = ⊤
  · subst q
    rw [cubeNorm, eLpNorm_exponent_top hm, eLpNormEssSup_count]
    exact iSup_le fun i => eNorm_le_eLpNorm_count f i hp.ne'
  have hpfin : p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq)).ne
  have hpr := ENNReal.toReal_pos hp.ne' hpfin
  have hqpos := hp.trans_le hpq
  have hqr := ENNReal.toReal_pos hqpos.ne' hq
  have hr : 1 ≤ q.toReal / p.toReal :=
    (one_le_div hpr).mpr (ENNReal.toReal_mono hq hpq)
  simp only [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hqpos.ne' hq hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hpfin hm, lintegral_count, tsum_fintype]
  rw [one_div q.toReal, ENNReal.rpow_inv_le_iff hqr, ← ENNReal.rpow_mul]
  convert sum_rpow_le_rpow_sum Finset.univ (fun i => ‖f i‖ₑ ^ p.toReal) hr using 1
  · simp [← ENNReal.rpow_mul, show p.toReal * (q.toReal / p.toReal) = q.toReal by field_simp]
  · ring_nf

end BinaryFourier
