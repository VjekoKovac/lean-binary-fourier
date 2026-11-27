module

public import BinaryFourier.Fourier
public import BinaryFourier.YoungEndpoints
import Mathlib.Tactic

/-!
# Comparison with the integer-lattice formulation

The theorem statements use finite arrays on the binary cube. This file proves that
their zero extensions have the same counting norms, Fourier transforms and
convolutions under ordinary addition in the integer lattice.
-/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace BinaryFourier

abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- Extend a function by zero along an injective parametrization of its finite support. -/
def zeroExtension {α β : Type} (e : α → β) (f : α → ℂ) : β → ℂ :=
  Function.extend e f (fun _ => 0)

theorem zeroExtension_apply {α β : Type} {e : α → β} (he : Function.Injective e)
    (f : α → ℂ) (a : α) : zeroExtension e f (e a) = f a :=
  he.extend_apply _ _ _

theorem zeroExtension_off {α β : Type} (e : α → β) (f : α → ℂ) {b : β}
    (hb : b ∉ Set.range e) : zeroExtension e f b = 0 := Function.extend_apply' _ _ _ hb

/-- Every supported lattice function is recovered by restricting to its finite index set. -/
theorem zeroExtension_restrict {α β : Type} {e : α → β} (he : Function.Injective e)
    (F : β → ℂ) (hF : Function.support F ⊆ Set.range e) :
    zeroExtension e (F ∘ e) = F := by
  funext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hb
    exact zeroExtension_apply he _ _
  · rw [zeroExtension_off _ _ hb]
    exact (not_not.mp (fun hne => hb (hF hne))).symm

/-- Zero extension is isometric for unnormalized counting measure, including at infinity. -/
theorem zeroExtension_norm {α β : Type} [Fintype α] [Countable β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {e : α → β} (he : Function.Injective e) (f : α → ℂ)
    {p : ℝ≥0∞} (hp : 0 < p) : eLpNorm (zeroExtension e f) p Measure.count = cubeNorm p f := by
  have hF := (measurable_of_countable (zeroExtension e f)).aestronglyMeasurable (μ := Measure.count)
  have hf := (measurable_of_countable f).aestronglyMeasurable (μ := Measure.count)
  unfold cubeNorm
  by_cases htop : p = ⊤
  · subst p
    rw [eLpNorm_exponent_top hF, eLpNorm_exponent_top hf, eLpNormEssSup_count, eLpNormEssSup_count]
    apply le_antisymm
    · apply iSup_le; intro b
      by_cases hb : b ∈ Set.range e
      · obtain ⟨a,rfl⟩ := hb
        rw [zeroExtension_apply he]
        exact le_iSup (fun j => ‖f j‖ₑ) a
      · simp [zeroExtension_off e f hb]
    · apply iSup_le; intro a
      exact (show ‖f a‖ₑ = ‖zeroExtension e f (e a)‖ₑ by rw [zeroExtension_apply he]).le.trans
        (le_iSup (fun b => ‖zeroExtension e f b‖ₑ) (e a))
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' htop hF,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' htop hf, lintegral_count, lintegral_count]
    congr 1
    have hsupport : Function.support (fun b => ‖zeroExtension e f b‖ₑ ^ p.toReal) ⊆ Set.range e := by
      intro b hb; by_contra h; apply hb
      simp [zeroExtension_off e f h, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp.ne' htop)]
    simpa only [zeroExtension_apply he] using (he.tsum_eq hsupport).symm

/-- The integer-lattice Fourier series of the zero extension is exactly the finite synthesis. -/
theorem lattice_synthesis {d} (f : Cube d → ℂ) (t : Torus d) :
    (∑' n : Lattice d, zeroExtension embed f n * mFourier (-n) t) = synthesis f t := by
  apply Eq.trans (embed_injective.tsum_eq (f := fun n => zeroExtension embed f n * mFourier (-n) t) ?_).symm
  · simp [synthesis, tsum_fintype, zeroExtension_apply embed_injective]
  · intro n hn; by_contra h; apply hn
    simp [zeroExtension_off embed f h]

/-- The ternary cube parametrizes all possible coordinate sums. -/
def ternaryEmbed {d} (x : SumCube d) : Lattice d := fun i => ((x i).val : ℤ)

theorem ternaryEmbed_injective {d} : Function.Injective (@ternaryEmbed d) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi : ((x i).val : ℤ) = (y i).val := congrFun h i
  exact_mod_cast hi

private theorem embedded_add {d} (x y : Cube d) :
    embed x + embed y = ternaryEmbed (coordSum x y) := by
  ext i
  simp [embed, ternaryEmbed, coordSum]

/-- Convolution in the additive group of the integer lattice. -/
def latticeConvolution {d} (F G : Lattice d → ℂ) (z : Lattice d) : ℂ :=
  ∑' y, F (z-y) * G y

private theorem lattice_convolution_sum {d} (f g : Cube d → ℂ) (z : Lattice d) :
    latticeConvolution (zeroExtension embed f) (zeroExtension embed g) z =
      ∑ x : Cube d, ∑ y : Cube d, if embed x + embed y = z then f x * g y else 0 := by
  classical
  let F (y : Lattice d) := zeroExtension embed f (z-y) * zeroExtension embed g y
  have hs : Function.support F ⊆ Set.range (@embed d) := by
    intro y hy; by_contra h; apply hy
    simp [F, zeroExtension_off embed g h]
  change (∑' y, F y) = _
  rw [← embed_injective.tsum_eq hs, tsum_fintype, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [F, zeroExtension_apply embed_injective, ← eq_sub_iff_add_eq]
  by_cases hz : z - embed y ∈ Set.range (@embed d)
  · obtain ⟨x,hx⟩ := hz
    rw [← hx, zeroExtension_apply embed_injective]
    simp [embed_injective.eq_iff]
  · rw [zeroExtension_off _ _ hz]
    simp [show ∀ x : Cube d, embed x ≠ z - embed y from fun x h => hz ⟨x,h⟩]

/-- The lattice convolution is the zero extension of precisely the ternary coefficients in the challenge. -/
theorem lattice_convolution {d} (f g : Cube d → ℂ) :
    latticeConvolution (zeroExtension embed f) (zeroExtension embed g) =
      zeroExtension ternaryEmbed (convolution f g) := by
  classical
  funext z
  rw [lattice_convolution_sum]
  by_cases hz : z ∈ Set.range (@ternaryEmbed d)
  · obtain ⟨a,rfl⟩ := hz
    rw [zeroExtension_apply ternaryEmbed_injective]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    have hadd : embed x + embed y = ternaryEmbed a ↔ ∀ i, (x i).val + (y i).val = (a i).val := by
      constructor
      · intro h i
        have hi : ((x i).val : ℤ) + (y i).val = (a i).val := congrFun h i
        exact_mod_cast hi
      · intro h; funext i
        change ((x i).val : ℤ) + (y i).val = (a i).val
        exact_mod_cast h i
    simp [hadd]
  · rw [zeroExtension_off _ _ hz]
    have hne (x y : Cube d) : embed x + embed y ≠ z :=
      fun h => hz ⟨coordSum x y, (embedded_add x y).symm.trans h⟩
    simp [hne]

theorem zeroExtension_support {α β : Type} (e : α → β) (f : α → ℂ) :
    Function.support (zeroExtension e f) ⊆ Set.range e := by
  intro b hb
  by_contra h
  exact hb (zeroExtension_off e f h)

/-- The source statement of the synthesis estimate, quantified over lattice functions
supported on the binary cube, is equivalent to the finite-array challenge. -/
theorem synthesis_lattice_iff {p q : ℝ≥0∞} (hp : 0 < p) : HasSynthesis p q ↔
    ∀ (d : ℕ), 0 < d → ∀ F : Lattice d → ℂ, Function.support F ⊆ Set.range embed →
      eLpNorm (fun t : Torus d => ∑' n : Lattice d, F n * mFourier (-n) t) q (haar d)
        ≤ eLpNorm F p Measure.count := by
  constructor
  · intro h d hd F hF
    let f := F ∘ embed
    have he : zeroExtension embed f = F := zeroExtension_restrict embed_injective F hF
    rw [← he]
    simp only [lattice_synthesis, zeroExtension_norm embed_injective f hp]
    exact h d hd f
  · intro h d hd f
    have H := h d hd (zeroExtension embed f) (zeroExtension_support embed f)
    simpa only [lattice_synthesis, zeroExtension_norm embed_injective f hp] using H

/-- The full lattice formulation of the convolution estimate with ordinary integer
addition and counting measure has exactly the same content as the challenge. -/
theorem young_lattice_iff {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) : HasYoung p q ↔
    ∀ (d : ℕ), 0 < d → ∀ F G : Lattice d → ℂ, Function.support F ⊆ Set.range embed →
      Function.support G ⊆ Set.range embed → eLpNorm (latticeConvolution F G) q Measure.count
        ≤ eLpNorm F p Measure.count * eLpNorm G p Measure.count := by
  constructor
  · intro h d hd F G hF hG
    let f := F ∘ embed
    let g := G ∘ embed
    have heF : zeroExtension embed f = F := zeroExtension_restrict embed_injective F hF
    have heG : zeroExtension embed g = G := zeroExtension_restrict embed_injective G hG
    rw [← heF, ← heG, lattice_convolution, zeroExtension_norm ternaryEmbed_injective _ hq,
      zeroExtension_norm embed_injective _ hp, zeroExtension_norm embed_injective _ hp]
    exact h d hd f g
  · intro h d hd f g
    have H := h d hd (zeroExtension embed f) (zeroExtension embed g)
      (zeroExtension_support _ _) (zeroExtension_support _ _)
    simpa only [lattice_convolution, zeroExtension_norm ternaryEmbed_injective _ hq,
      zeroExtension_norm embed_injective _ hp] using H

end BinaryFourier
