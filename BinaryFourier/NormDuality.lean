module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Tactic

/-! Norming test functions for complex bilinear integration. This treats both
endpoint exponents, using a measurable unit phase at zeros and indicators of
measurable sets for the essential supremum. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace BinaryFourier

private def normingPhase (z : ℂ) : ℂ := if z = 0 then 1 else (‖z‖ : ℂ) / z

private theorem measurable_phase : Measurable normingPhase := by
  unfold normingPhase
  exact Measurable.ite (measurableSet_singleton (0:ℂ)) measurable_const (by fun_prop)

private theorem phase_norm (z : ℂ) : ‖normingPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [normingPhase, hz]
  · simp [normingPhase, hz]

private theorem phase_mul (z : ℂ) : z * normingPhase z = ‖z‖ := by
  by_cases hz : z = 0 <;> simp [normingPhase, hz, field]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Removal of the complex phase converts arbitrary nonnegative norming weights
into legitimate test functions for the bilinear pairing. -/
private theorem test_weight {h : α → ℂ} (hh : Measurable h) {r t C : ℝ≥0∞}
    [r.HolderConjugate t] (hh' : MemLp h r μ)
    (test : ∀ g : α → ℂ, MemLp g t μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g t μ)
    (v : α → ℝ) (hv : Measurable v) (hv' : MemLp v t μ) (hv0 : ∀ x, 0 ≤ v x) :
    (∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal (v x) ∂μ) ≤ C * eLpNorm v t μ := by
  let g (x : α) : ℂ := normingPhase (h x) * (v x : ℂ)
  have hgm : Measurable g := (measurable_phase.comp hh).mul (Complex.continuous_ofReal.measurable.comp hv)
  have hgn (x : α) : ‖g x‖ = ‖v x‖ := by simp [g, phase_norm]
  have hn : eLpNorm g t μ = eLpNorm v t μ := eLpNorm_congr_eNorm_ae hgm.aestronglyMeasurable
    hv.aestronglyMeasurable (.of_forall fun x => by simpa only [← ofReal_norm] using congrArg ENNReal.ofReal (hgn x))
  have hgLp : MemLp g t μ := (show eLpNorm g t μ < ⊤ from hn ▸ hv')
  have heq (x : α) : h x * g x = (↑(‖h x‖ * v x) : ℂ) := by simp [g, ← mul_assoc, phase_mul]
  have hi : Integrable (fun x => ‖h x‖ * v x) μ := hh'.norm.integrable_mul hv'
  have h0 : ∀ x, 0 ≤ ‖h x‖ * v x := fun x => mul_nonneg (norm_nonneg _) (hv0 _)
  have H := test g hgLp
  simp only [heq, integral_complex_ofReal, hn] at H
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg_of_ae (.of_forall h0)),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)] at H
  simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] at H
  exact H

/-- A bilinear pairing bound against the conjugate space controls the full Lʳ norm. -/
theorem eLpNorm_le_of_pairing [IsFiniteMeasure μ] {h : α → ℂ} (hh : Measurable h) {r t C : ℝ≥0∞}
    [hc : r.HolderConjugate t] (hh' : MemLp h r μ)
    (test : ∀ g : α → ℂ, MemLp g t μ → ‖∫ x, h x * g x ∂μ‖ₑ ≤ C * eLpNorm g t μ) :
    eLpNorm h r μ ≤ C := by
  have W := test_weight hh hh' test
  rcases eq_or_ne r 1 with rfl | hr1
  · have ht : t = ⊤ := ENNReal.HolderConjugate.unique 1 t ⊤
    subst t
    have H := W (fun _ => 1) measurable_const (memLp_const _) (fun _ => zero_le_one)
    rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
    apply le_trans (b := C * eLpNorm (fun _ : α => (1:ℝ)) ⊤ μ)
    · simpa using H
    · calc _ ≤ C * 1 := by
             gcongr
             rw [eLpNorm_exponent_top aestronglyMeasurable_const]
             exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun _ => by simp)
           _ = _ := mul_one C
  rcases eq_or_ne r ⊤ with rfl | hrt
  · have ht : t = 1 := ENNReal.HolderConjugate.unique ⊤ t 1
    subst t
    rw [eLpNorm_exponent_top hh.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hh.eNorm.aemeasurable
    intro A hA hA'
    let v := A.indicator (fun _ : α => (1:ℝ))
    have hm : Measurable v := measurable_const.indicator hA
    have hn (x : α) : 0 ≤ v x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have H := W v hm ((memLp_const (1:ℝ)).indicator hA.nullMeasurableSet) hn
    have eq (x : α) : ‖h x‖ₑ * ENNReal.ofReal (v x) = A.indicator (fun y => ‖h y‖ₑ) x := by
      by_cases ha : x ∈ A <;> simp [v, ha]
    simpa [eq, lintegral_indicator hA, v, eLpNorm_indicator_const hA.nullMeasurableSet one_ne_zero ENNReal.one_ne_top] using H
  have hr := ENNReal.HolderConjugate.one_le r t
  have hrR : 1 < r.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt).mpr (lt_of_le_of_ne hr (Ne.symm hr1))
  let a := r.toReal - 1
  have ha : 0 < a := sub_pos.mpr hrR
  have ht : t ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt t r).mpr (lt_of_le_of_ne hr (Ne.symm hr1))).ne
  have ht0 : t ≠ 0 := ENNReal.HolderConjugate.ne_zero t r
  have he : t * ENNReal.ofReal a = r := by
    rw [show ENNReal.ofReal a = r - 1 by dsimp [a]; rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_toReal hrt]; norm_num,
      ← ENNReal.HolderConjugate.div_conj_eq_sub_one (p:=r) (q:=t)]
    exact ENNReal.mul_div_cancel ht0 ht
  let v (x : α) := ‖h x‖ ^ a
  have hm : Measurable v := hh.norm.pow_const a
  have hn : eLpNorm v t μ = (eLpNorm h r μ)^a := by dsimp only [v]; rw [eLpNorm_norm_rpow _ hh.aestronglyMeasurable ha, he]
  have hvLp : MemLp v t μ := (show eLpNorm v t μ < ⊤ from hn ▸ ENNReal.rpow_lt_top_of_nonneg ha.le hh'.eLpNorm_lt_top.ne)
  have H := W v hm hvLp (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have eq (x : α) : ‖h x‖ₑ * ENNReal.ofReal (v x) = ‖h x‖ₑ ^ r.toReal := by
    dsimp only [v]
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le, ofReal_norm,
      show r.toReal = 1 + a by dsimp [a]; ring, ENNReal.rpow_add_of_nonneg 1 a zero_le_one ha.le,
      ENNReal.rpow_one]
  simp only [eq, hn] at H
  have I := lintegral_rpow_eNorm_eq_rpow_eLpNorm' (μ:=μ) (f:=h) (by linarith : 0 < r.toReal)
  rw [← eLpNorm_eq_eLpNorm' (ENNReal.HolderConjugate.ne_zero r t) hrt hh.aestronglyMeasurable] at I
  rw [I, show r.toReal = 1+a by dsimp [a]; ring, ENNReal.rpow_add_of_nonneg 1 a zero_le_one ha.le,
    ENNReal.rpow_one] at H
  by_cases hz : eLpNorm h r μ = 0
  · simp [hz]
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hz) ha.le).ne'
    (ENNReal.rpow_lt_top_of_nonneg ha.le hh'.eLpNorm_lt_top.ne).ne).mp H

end BinaryFourier
