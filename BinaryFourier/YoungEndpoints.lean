module

public import BinaryFourier.FiniteNorm
public import BinaryFourier.Young
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-! # Endpoint bounds for the binary convolution
The point-mass decomposition gives the complete edge p=1. At q=∞, each
fiber of addition is a partial matching, so finite Cauchy–Schwarz applies. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace BinaryFourier

/-- Coordinatewise sum in the integer lattice, with its natural ternary codomain. -/
def coordSum {d : ℕ} (x y : Cube d) : SumCube d := fun i =>
  ⟨(x i).val + (y i).val, by have := (x i).isLt; have := (y i).isLt; omega⟩

private theorem coordSum_eq {d : ℕ} (x y : Cube d) (z : SumCube d) :
    coordSum x y = z ↔ ∀ i, (x i).val + (y i).val = (z i).val := by
  constructor
  · intro h i
    exact congrArg Fin.val (congrFun h i)
  · intro h
    exact funext fun i => Fin.ext (h i)

private theorem count_one {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℂ) :
    cubeNorm 1 f = ∑ x, ‖f x‖ₑ := by
  rw [cubeNorm, eLpNorm_one_eq_lintegral_eNorm (by fun_prop), lintegral_count, tsum_fintype]

/-- For every q≥1, the sharp constant 1 works when p=1. -/
theorem young_one_left {q : ℝ≥0∞} (hq : 1 ≤ q) : HasYoung 1 q := by
  classical
  intro d _ f g
  let A (x y : Cube d) := ({coordSum x y} : Set (SumCube d)).indicator
    (fun _ => f x * g y)
  have rep : convolution f g = ∑ x, ∑ y, A x y := by
    funext z
    simp only [convolution, Finset.sum_apply, A, Set.indicator_apply, Set.mem_singleton_iff,
      ← coordSum_eq, eq_comm (a := z)]
  have normA (x y : Cube d) : eLpNorm (A x y) q Measure.count = ‖f x‖ₑ * ‖g y‖ₑ := by
    dsimp only [A]
    rw [eLpNorm_indicator_const' (measurableSet_singleton _).nullMeasurableSet
      (by simp) (zero_lt_one.trans_le hq).ne']
    simp
  rw [rep, cubeNorm, count_one, count_one, Finset.sum_mul]
  apply (eLpNorm_sum_le hq).trans
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  simpa only [← normA] using
    (eLpNorm_sum_le (μ := Measure.count) (f := A x) hq)

private def fiber {d : ℕ} (z : SumCube d) : Finset (Cube d × Cube d) :=
  Finset.univ.filter fun a => coordSum a.1 a.2 = z

private theorem fiber_fst_inj {d : ℕ} (z : SumCube d) :
    Set.InjOn Prod.fst (fiber z : Set (Cube d × Cube d)) := by
  rintro ⟨x,y⟩ ha ⟨x',y'⟩ hb h
  change x = x' at h
  subst x'
  refine Prod.ext (x := (x,y)) (y := (x,y')) rfl ?_
  apply funext
  intro i
  apply Fin.ext
  have h₁ := (coordSum_eq x y z).mp (Finset.mem_filter.mp ha).2 i
  have h₂ := (coordSum_eq x y' z).mp (Finset.mem_filter.mp hb).2 i
  change (y i).val = (y' i).val
  omega

private theorem fiber_snd_inj {d : ℕ} (z : SumCube d) :
    Set.InjOn Prod.snd (fiber z : Set (Cube d × Cube d)) := by
  rintro ⟨x,y⟩ ha ⟨x',y'⟩ hb h
  change y = y' at h
  subst y'
  refine Prod.ext (x := (x,y)) (y := (x',y)) ?_ rfl
  apply funext
  intro i
  apply Fin.ext
  have h₁ := (coordSum_eq x y z).mp (Finset.mem_filter.mp ha).2 i
  have h₂ := (coordSum_eq x' y z).mp (Finset.mem_filter.mp hb).2 i
  change (x i).val = (x' i).val
  omega

private theorem count_two {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℂ) :
    cubeNorm 2 f = (∑ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (measurable_of_countable f).aestronglyMeasurable, lintegral_count, tsum_fintype]
  norm_num

/-- The ℓ² × ℓ² → ℓ∞ convolution inequality on each ternary cube. -/
theorem young_two_top : HasYoung 2 ⊤ := by
  classical
  intro d _ f g
  rw [cubeNorm, eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
    eLpNormEssSup_count, count_two, count_two]
  apply iSup_le
  intro z
  have hs : convolution f g z = ∑ a ∈ fiber z, f a.1 * g a.2 := by
    simp only [convolution, fiber, Finset.sum_filter, Fintype.sum_prod_type, coordSum_eq]
  have sum_le {α β : Type} [Fintype β] [DecidableEq β] (s : Finset α) (k : α → β)
      (hk : Set.InjOn k (↑s)) (F : β → ℝ≥0∞) :
      ∑ a ∈ s, F (k a) ≤ ∑ b, F b := by
    rw [← Finset.sum_image hk]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => bot_le)
  rw [hs]
  calc
    _ ≤ ∑ a ∈ fiber z, ‖f a.1‖ₑ * ‖g a.2‖ₑ := by
      simpa only [eNorm_mul] using (eNorm_sum_le (fiber z) (fun a => f a.1 * g a.2))
    _ ≤ _ := (ENNReal.inner_le_Lp_mul_Lq (fiber z) (fun a => ‖f a.1‖ₑ)
      (fun a => ‖g a.2‖ₑ) (Real.holderConjugate_iff.mpr (by norm_num) :
        (2 : ℝ).HolderConjugate 2)).trans <|
      mul_le_mul' (ENNReal.rpow_le_rpow (sum_le _ _ (fiber_fst_inj z) (fun x => ‖f x‖ₑ ^ (2 : ℝ))) (by norm_num))
        (ENNReal.rpow_le_rpow (sum_le _ _ (fiber_snd_inj z) (fun x => ‖g x‖ₑ ^ (2 : ℝ))) (by norm_num))

/-- Theorem 6 at the infinite output exponent, for every admissible input exponent. -/
theorem young_top_iff {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasYoung p ⊤ ↔ youngRange p ⊤ := by
  refine ⟨hasYoung_imp_youngRange hp le_top, fun h => ?_⟩
  have hp0 := zero_lt_one.trans_le hp
  have hreal : ((2 : ℝ≥0∞)⁻¹).toReal ≤ (p⁻¹).toReal := by
    simpa [youngRange, reciprocal, one_div] using h
  have hp2 : p ≤ 2 := ENNReal.inv_le_inv.mp <|
    (ENNReal.toReal_le_toReal (by norm_num) (by simp [hp0.ne'])).mp hreal
  intro d hd f g
  exact (young_two_top d hd f g).trans <| mul_le_mul'
    (cubeNorm_antitone hp0 hp2 f) (cubeNorm_antitone hp0 hp2 g)

/-- Theorem 6 at the output exponent one. -/
theorem young_one_iff {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasYoung p 1 ↔ youngRange p 1 := by
  refine ⟨hasYoung_imp_youngRange hp le_rfl, fun h => ?_⟩
  have hlog : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have hr : (1 : ℝ) ≤ (p⁻¹).toReal := by
    simpa [youngRange, reciprocal, hlog, show (2 : ℝ) + 2 = 4 by norm_num] using h
  have hreal : ((1 : ℝ≥0∞)⁻¹).toReal ≤ (p⁻¹).toReal := by simpa using hr
  have hp1 : p ≤ 1 := ENNReal.inv_le_inv.mp <|
    (ENNReal.toReal_le_toReal (by simp) (by simp [(zero_lt_one.trans_le hp).ne'])).mp hreal
  exact hp1.antisymm hp ▸ young_one_left le_rfl

end BinaryFourier
