module

public import BinaryFourier.Fourier
public import BinaryFourier.NormDuality
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # The two forms of the binary Fourier estimate
The Fourier kernels in the paper have the same negative sign. With the
bilinear integral pairing there is consequently no reflection of frequencies. -/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus
open scoped ENNReal
namespace BinaryFourier

attribute [local instance] instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance (d : ℕ) : IsProbabilityMeasure (haar d) :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure (Torus d)))

private theorem pairing_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u v : α → ℂ) (p t : ℝ≥0∞) [p.HolderConjugate t] :
    ‖∫ x, u x * v x ∂μ‖ₑ ≤ eLpNorm u p μ * eLpNorm v t μ :=
  (eNorm_integral_le_lintegral_eNorm _).trans <| lintegral_eNorm_le_eLpNorm_one.trans
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (φ := u) (f := v) zero_lt_one)

private theorem cube_memLp {d : ℕ} (p : ℝ≥0∞) (f : Cube d → ℂ) : MemLp f p Measure.count :=
  eLpNorm_count_lt_top_of_lt (fun _ => eNorm_lt_top)

/-- Exact adjoint formula with the bilinear pairing and counting measure. -/
theorem fourier_pairing {d : ℕ} (f : Cube d → ℂ) (g : Torus d → ℂ)
    (hg : Integrable g (haar d)) :
    (∫ t, synthesis f t * g t ∂haar d) = ∫ x, f x * restriction g x ∂Measure.count := by
  rw [integral_count]
  let k (x : Cube d) : Torus d → ℂ := fun t => mFourier (-(embed x)) t
  have hk (x : Cube d) : MemLp (k x) ⊤ (haar d) :=
    (mFourier _).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg' : MemLp g 1 (haar d) := memLp_one_iff_integrable.mpr hg
  have hi (x : Cube d) : Integrable (fun t => f x * (k x t * g t)) (haar d) :=
    ((hk x).integrable_mul hg').const_mul _
  simp_rw [synthesis, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun x _ => hi x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_const_mul]
  rfl

/-- For all exponents in [1,∞], the synthesis and restriction bounds are dual. -/
theorem fourier_duality {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    HasSynthesis p q ↔ HasRestriction p q := by
  let : p.HolderConjugate (conjugateExp p) := .conjExponent hp
  let : q.HolderConjugate (conjugateExp q) := .conjExponent hq
  have hq' : 1 ≤ conjugateExp q := ENNReal.HolderConjugate.one_le (conjugateExp q) q
  constructor
  · intro h d hd g hg
    unfold cubeNorm
    apply eLpNorm_le_of_pairing (t := p) (measurable_of_countable _) (cube_memLp _ _)
    intro f _
    rw [show (fun x => restriction g x * f x) = (fun x => f x * restriction g x) from
      funext fun x => mul_comm _ _, ← fourier_pairing f g (hg.integrable hq')]
    calc
      _ ≤ eLpNorm (synthesis f) q (haar d) * eLpNorm g (conjugateExp q) (haar d) :=
        pairing_le _ _ _ _ _
      _ ≤ cubeNorm p f * eLpNorm g (conjugateExp q) (haar d) :=
        mul_le_mul' (h d hd f) le_rfl
      _ = _ := mul_comm _ _
  · intro h d hd f
    have hF := synthesis_continuous f
    apply eLpNorm_le_of_pairing (t := conjugateExp q) hF.measurable
      (hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro g hg
    rw [fourier_pairing f g (hg.integrable hq')]
    exact (pairing_le _ f (restriction g) p (conjugateExp p)).trans <|
      mul_le_mul' le_rfl (h d hd g hg)

end BinaryFourier
