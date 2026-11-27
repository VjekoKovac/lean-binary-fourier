module

public import BinaryFourier.Fourier
public import BinaryFourier.Young
import Mathlib.Tactic

/-! # The upper endpoint of the Fourier synthesis range
The binary indicator reaches its maximum at frequency zero. Since Haar measure
assigns positive mass to open sets, the essential supremum sees this value. -/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace BinaryFourier

local instance (d : ℕ) : Measure.IsOpenPosMeasure (haar d) := by
  unfold haar
  infer_instance

private theorem synthesis_at_zero {d} (f : Cube d → ℂ) :
    synthesis f 0 = ∑ x, f x := by
  simp [synthesis, mFourier]

/-- For a Fourier polynomial any point evaluation is bounded by the essential supremum. -/
theorem synthesis_le_sup {d} (f : Cube d → ℂ) (t : Torus d) :
    ‖synthesis f t‖ₑ ≤ eLpNorm (synthesis f) ⊤ (haar d) := by
  have hc := synthesis_continuous f
  rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
  have hs := (haar d).dense_of_ae (eNorm_ae_le_eLpNormEssSup (synthesis f) (haar d))
  have hclosed : IsClosed {u | ‖synthesis f u‖ₑ ≤ eLpNormEssSup (synthesis f) (haar d)} :=
    isClosed_le hc.eNorm continuous_const
  exact hclosed.closure_subset (hs t)

/-- The sharp necessity at infinity comes from the two equal coefficients in dimension one. -/
theorem synthesis_top_iff {p : ℝ≥0∞} (hp : 1 ≤ p) : HasSynthesis p ⊤ ↔ p = 1 := by
  refine ⟨fun h => ?_, fun hp₁ => hp₁ ▸ synthesis_one ⊤⟩
  have hp₀ := (zero_lt_one.trans_le hp).ne'
  have htwo := (synthesis_le_sup (fun _ : Cube 1 => (1 : ℂ)) 0).trans (h 1 (by decide) _)
  rw [synthesis_at_zero, cubeNorm_one_indicator hp₀] at htwo
  have hnum : ‖(∑ _ : Cube 1, (1 : ℂ))‖ₑ = 2 := by
    rw [← ofReal_norm]; norm_num [Fintype.card_pi]
  rw [hnum] at htwo
  apply le_antisymm _ hp
  by_contra! hp₁
  have hr : reciprocal p < 1 := by
    have hi : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.mpr hp₁
    simpa [reciprocal] using (ENNReal.toReal_lt_toReal (lt_trans hi ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hi
  exact (not_lt_of_ge htwo) (by simpa using
    ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) hr)

end BinaryFourier
