module

public import BinaryFourier.FourierTensor
public import BinaryFourier.FourierDuality
public import BinaryFourier.Phase
public import BinaryFourier.FourierRange
public import BinaryFourier.FourierNecessary
public import BinaryFourier.Perturbation
public import BinaryFourier.TwoPointComparison
import Mathlib.Tactic

/-! # The sharp binary Hausdorff–Young inequality and its dual -/

@[expose] public section

noncomputable section

namespace BinaryFourier

open MeasureTheory Set Real
open scoped ENNReal

private lemma reciprocal_threshold {p : ℝ≥0∞} (hp : 0 < p) {r : ℝ} (hr : 0 < r) :
    1/r ≤ reciprocal p ↔ p ≤ ENNReal.ofReal r := by
  have hpr : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hp.ne'
  have hrr : (ENNReal.ofReal r)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne'
  have he : ((ENNReal.ofReal r)⁻¹).toReal = 1/r := by
    simp [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le, one_div]
  rw [←he, reciprocal, ENNReal.toReal_le_toReal hrr hpr, ENNReal.inv_le_inv]

private lemma centralBinomial_two : centralBinomial 2 = 2 := by
  unfold centralBinomial
  norm_num [Real.Gamma_nat_eq_factorial]

/-- The one-dimensional tests force each branch of the stated range. -/
theorem fourierRange_of_synthesis {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf : HasSynthesis p q) : fourierRange p q := by
  have hp0 := zero_lt_one.trans_le hp
  by_cases hqt : q = ⊤
  · subst q
    rw [(synthesis_top_iff hp).1 hf]
    simp [fourierRange, reciprocal]
  by_cases hq₂ : 2 ≤ q
  · simpa only [fourierRange, ite_eq_right hqt, ite_eq_left hq₂] using synthesis_gamma_necessary hp hq hqt hf
  · simpa only [fourierRange, ite_eq_right hqt, ite_eq_right hq₂] using
      (reciprocal_threshold hp0 (show (0 : ℝ) < 2 by norm_num)).2
        (by simpa using synthesis_imp_le_two hq hf)

/-- Tensorization of the sharp complex two-point estimate at the critical exponent. -/
private theorem critical_synthesis (q : ℝ≥0∞) (hq : 2 < q) (hqt : q ≠ ⊤) :
    HasSynthesis (ENNReal.ofReal (q.toReal / Real.logb 2 (centralBinomial q.toReal))) q := by
  let Q := q.toReal
  let P := Q / Real.logb 2 (centralBinomial Q)
  have hQ : 2 < Q := by
    simpa [Q] using (ENNReal.toReal_lt_toReal (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hqt).2 hq
  obtain ⟨hP, hP2, hsub, he⟩ := critical_fourier_exponent hQ
  change 1 < P at hP
  change P < 2 at hP2
  have hp0 : 0 < P := by linarith
  have hq0 : 0 < Q := by linarith
  have hep : (2:ℝ)^(Q/P) = centralBinomial Q := by
    rw [he, Real.rpow_logb (by norm_num) (by norm_num)]
    unfold centralBinomial
    exact div_pos (Gamma_pos_of_pos (by positivity)) (sq_pos_of_pos (Gamma_pos_of_pos (by positivity)))
  have hend : TwoPoint.moment (Q/2) 1 ≤ 2*π*2^(Q/P) := by
    rw [moment_one_eq_centralBinomial hq0.le, hep]
  have hpq : ENNReal.ofReal P ≤ q := by
    rw [← ENNReal.ofReal_toReal hqt]
    exact ENNReal.ofReal_le_ofReal (le_of_lt (hP2.trans hQ))
  apply hasSynthesis_of_twoPoint (ENNReal.ofReal_pos.mpr hp0) hpq hqt
  unfold FourierTwoPointBound
  rw [ENNReal.toReal_ofReal hp0.le]
  exact complex_two_point_of_moment hp0 hq0
    (fun _ hs => TwoPoint.moment_le_of_endpoint hP hP2 hq0 hsub hend hs)

/-- Combining the critical finite estimates with the Parseval and supremum endpoints. -/
private theorem synthesis_of_fourierRange
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hrange : fourierRange p q) : HasSynthesis p q := by
  have hp0 := zero_lt_one.trans_le hp
  by_cases hqt : q = ⊤
  · subst q
    have h : 1 ≤ reciprocal p := by simpa [fourierRange] using hrange
    have hpp : p ≤ 1 := by
      simpa using (reciprocal_threshold hp0 zero_lt_one).1 (by simpa using h)
    exact (le_antisymm hpp hp) ▸ synthesis_one ⊤
  by_cases hq₂ : 2 < q
  · have hqr : (2 : ℝ) < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hqt).2 hq₂
    let P := q.toReal / Real.logb 2 (centralBinomial q.toReal)
    obtain ⟨hP, _, _, he⟩ := critical_fourier_exponent hqr
    have hqp : q.toReal / P = Real.logb 2 (centralBinomial q.toReal) := he
    have hprec : 1/P ≤ reciprocal p := by
      have h : Real.logb 2 (centralBinomial q.toReal)/q.toReal ≤ reciprocal p := by
        simpa only [fourierRange, ite_eq_right hqt, ite_eq_left hq₂.le] using hrange
      rw [←hqp] at h
      have eq : (q.toReal/P)/q.toReal = 1/P := by field_simp
      rwa [eq] at h
    have hpp := (reciprocal_threshold hp0 (show 0 < P by linarith)).mp hprec
    exact fun d hd f => (critical_synthesis q hq₂ hqt d hd f).trans (cubeNorm_antitone hp0 hpp f)
  have hqle := le_of_not_gt hq₂
  have half : 1/2 ≤ reciprocal p := by
    rcases eq_or_lt_of_le hqle with hqeq | hqlt
    · subst q
      simpa [fourierRange, centralBinomial_two] using hrange
    · simpa [fourierRange, hqt, not_le_of_gt hqlt] using hrange
  have hp₂ : p ≤ 2 := by
    simpa using (reciprocal_threshold hp0 (show (0:ℝ)<2 by norm_num)).1 half
  exact synthesis_of_le_two hp0 hp₂ hqle

/-- Theorem 1 of Crmarić–Kovač–Shiraki, arXiv:2507.01359v1. -/
theorem fourier_characterization (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (HasSynthesis p q ↔ fourierRange p q) ∧ (HasRestriction p q ↔ fourierRange p q) := by
  have hs : HasSynthesis p q ↔ fourierRange p q :=
    ⟨fourierRange_of_synthesis hp hq, synthesis_of_fourierRange hp⟩
  exact ⟨hs, (fourier_duality hp hq).symm.trans hs⟩

end BinaryFourier
