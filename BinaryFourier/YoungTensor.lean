module
public import BinaryFourier.Young
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

/-! # Tensorizing the binary four-point inequality

The last-coordinate induction in §8 of Crmarić–Kovač–Shiraki, written using a
first coordinate and `Fin.cons`. Finite Minkowski is from Mathlib.
-/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace BinaryFourier.YoungTensor

/-- Finite counting norm on nonnegative coefficients. -/
def finiteNorm {α : Type*} [Fintype α] (p : ℝ) (f : α → ℝ≥0) : ℝ≥0 :=
  (∑ x, f x ^ p) ^ (1 / p)

/-- The three coefficients in the product of two linear polynomials. -/
def digitConv (f g : Fin 2 → ℝ≥0) (k : Fin 3) : ℝ≥0 :=
  ∑ i, ∑ j, if i.val + j.val = k.val then f i * g j else 0

/-- The scalar four-point estimate used for the dimension induction. -/
def FourPointBound (p q : ℝ) : Prop := ∀ (f g : Fin 2 → ℝ≥0),
  finiteNorm q (digitConv f g) ≤ finiteNorm p f * finiteNorm p g

private def conv {d : ℕ} (f g : Cube d → ℝ≥0) (z : SumCube d) : ℝ≥0 :=
  ∑ x : Cube d, ∑ y : Cube d,
    if ∀ i, (x i).val + (y i).val = (z i).val then f x * g y else 0

private theorem sum_cons {d : ℕ} {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin (d + 1) → α) → M) :
    ∑ v, f v = ∑ x : Fin d → α, ∑ a : α, f (Fin.cons a x) := by
  let e := Fin.consEquiv (n := d) (fun _ => α)
  rw [← e.sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem finiteNorm_slice {d : ℕ} {α : Type*} [Fintype α] (p : ℝ) (hp : 0 < p)
    (f : (Fin (d + 1) → α) → ℝ≥0) :
    finiteNorm p f = finiteNorm p (fun x : Fin d → α => finiteNorm p (fun a => f (Fin.cons a x))) := by
  simp only [finiteNorm, ← NNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', NNReal.rpow_one]
  rw [sum_cons]

private theorem finiteNorm_zero {α : Type*} [Fintype α] {p : ℝ} (hp : 0 < p) :
    finiteNorm p (fun _ : α => 0) = 0 := by simp [finiteNorm, NNReal.zero_rpow hp.ne', hp.ne']

private theorem finiteNorm_mono {α : Type*} [Fintype α] {p : ℝ} (hp : 0 ≤ p)
    {f g : α → ℝ≥0} (hg : ∀ x, f x ≤ g x) : finiteNorm p f ≤ finiteNorm p g := by
  unfold finiteNorm
  gcongr with x
  exact hg x

private theorem finiteNorm_sum_le {α β : Type*} [Fintype α] [Fintype β] (p : ℝ) (hp : 1 ≤ p)
    (F : β → α → ℝ≥0) : finiteNorm p (fun x => ∑ b, F b x) ≤ ∑ b, finiteNorm p (F b) := by
  classical
  have chain (s : Finset β) : finiteNorm p (fun x => ∑ b ∈ s, F b x) ≤ ∑ b ∈ s, finiteNorm p (F b) := by
    induction s using Finset.induction_on with
    | empty => simp [finiteNorm_zero (zero_lt_one.trans_le hp)]
    | insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact (NNReal.Lp_add_le Finset.univ (F b) (fun x => ∑ c ∈ s, F c x) hp).trans
        (add_le_add le_rfl ih)
  exact chain Finset.univ

private theorem conv_slice {d : ℕ} (f g : Cube (d+1) → ℝ≥0) (z : SumCube d) (k : Fin 3) :
    conv f g (Fin.cons k z) = ∑ x : Cube d, ∑ y : Cube d,
      if ∀ i, (x i).val + (y i).val = (z i).val then
        digitConv (fun a => f (Fin.cons a x)) (fun a => g (Fin.cons a y)) k else 0 := by
  classical
  unfold conv
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [sum_cons (d := d) (α := Fin 2)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : ∀ i, (x i).val + (y i).val = (z i).val
  · simp [digitConv, Fin.forall_fin_succ, h]
  · simp [Fin.forall_fin_succ, h]

private theorem conv_tensor {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hfour : FourPointBound p q)
    (d : ℕ) (f g : Cube d → ℝ≥0) : finiteNorm q (conv f g) ≤ finiteNorm p f * finiteNorm p g := by
  induction d with
  | zero =>
    simp [finiteNorm, conv, ← NNReal.rpow_mul, (zero_lt_one.trans_le hq).ne', hp.ne']
  | succ d ih =>
    let F (x : Cube d) (a : Fin 2) := f (Fin.cons a x)
    let G (x : Cube d) (a : Fin 2) := g (Fin.cons a x)
    let f' x := finiteNorm p (F x)
    let g' x := finiteNorm p (G x)
    have hlocal (z : SumCube d) : finiteNorm q (fun k => conv f g (Fin.cons k z)) ≤ conv f' g' z := by
      rw [show (fun k => conv f g (Fin.cons k z)) = (fun k => ∑ x : Cube d, ∑ y : Cube d,
        if ∀ i, (x i).val + (y i).val = (z i).val then digitConv (F x) (G y) k else 0) from
        funext (conv_slice f g z)]
      apply (finiteNorm_sum_le q hq _).trans
      apply Finset.sum_le_sum
      intro x _
      apply (finiteNorm_sum_le q hq _).trans
      apply Finset.sum_le_sum
      intro y _
      by_cases h : ∀ i, (x i).val + (y i).val = (z i).val
      · simpa [h, f', g'] using hfour (F x) (G y)
      · simp [h, finiteNorm_zero (zero_lt_one.trans_le hq)]
    rw [finiteNorm_slice q (zero_lt_one.trans_le hq), finiteNorm_slice p hp f, finiteNorm_slice p hp g]
    exact (finiteNorm_mono (zero_le_one.trans hq) hlocal).trans (ih f' g')

private theorem cubeNorm_finite {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (f : α → ℂ) :
    cubeNorm p f = (finiteNorm p.toReal (fun x => ‖f x‖₊) : ℝ≥0∞) := by
  rw [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' (by fun_prop), lintegral_count,
    tsum_fintype, finiteNorm, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  simp only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg, eNorm_eq_nnNorm]

private theorem nnNorm_convolution_le {d : ℕ} (f g : Cube d → ℂ) (z : SumCube d) :
    ‖convolution f g z‖₊ ≤ conv (fun x => ‖f x‖₊) (fun y => ‖g y‖₊) z := by
  unfold convolution conv
  apply (nnNorm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  apply (nnNorm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro y _
  split <;> simp_all

/-- Section 8 of the paper: the four nonnegative input coefficients suffice for every
positive dimension and all complex coefficients. Both exponents here are finite. -/
theorem hasYoung_of_fourPoint {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hp' : p ≠ ⊤) (hq' : q ≠ ⊤)
    (hfour : FourPointBound p.toReal q.toReal) : HasYoung p q := by
  intro d _ f g
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hq0 := (zero_lt_one.trans_le hq).ne'
  have hqr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq' hq
  rw [cubeNorm_finite hq0 hq', cubeNorm_finite hp0 hp', cubeNorm_finite hp0 hp', ← ENNReal.coe_mul,
    ENNReal.coe_le_coe]
  exact (finiteNorm_mono ENNReal.toReal_nonneg (nnNorm_convolution_le f g)).trans
    (conv_tensor (ENNReal.toReal_pos hp0 hp') hqr hfour d _ _)

/-- The paper's four-point inequality in the order of its coefficients `0,1,2`. -/
theorem fourPointBound_iff {p q : ℝ} : FourPointBound p q ↔
    ∀ a b c d : ℝ≥0, ((a*c)^q + (a*d + b*c)^q + (b*d)^q)^(1/q) ≤
      (a^p + b^p)^(1/p) * (c^p + d^p)^(1/p) := by
  have hd (f g : Fin 2 → ℝ≥0) : finiteNorm q (digitConv f g) =
      ((f 0 * g 0)^q + (f 0 * g 1 + f 1 * g 0)^q + (f 1 * g 1)^q)^(1/q) := by
    simp only [finiteNorm, digitConv, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num [add_assoc]
  constructor
  · intro h a b c d
    have H := h ![a,b] ![c,d]
    rw [hd] at H
    simpa [finiteNorm, Fin.sum_univ_two] using H
  · intro h f g
    rw [hd]
    simpa [finiteNorm, Fin.sum_univ_two] using h (f 0) (f 1) (g 0) (g 1)

/-- Only the largest allowed input exponent needs to be treated in the four-point lemma. -/
theorem fourPointBound_antitone {p r q : ℝ} (hp : 0 < p) (hpr : p ≤ r)
    (hfour : FourPointBound r q) : FourPointBound p q := by
  rw [fourPointBound_iff] at hfour ⊢
  intro a b c d
  exact (hfour a b c d).trans (mul_le_mul' (NNReal.rpow_add_rpow_le a b hp hpr)
    (NNReal.rpow_add_rpow_le c d hp hpr))

/-- Sufficiency for all input exponents at a fixed finite output exponent follows from the
single sharp four-point bound `p(q)=2q/log₂(2^q+2)`. The range rules out `p=∞`. -/
theorem hasYoung_of_sharpFourPoint {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hfour : FourPointBound (2 * q.toReal / Real.logb 2 ((2 : ℝ)^q.toReal + 2)) q.toReal)
    (hrange : youngRange p q) : HasYoung p q := by
  have hqr := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq'
  have hlog : 0 < Real.logb 2 ((2 : ℝ)^q.toReal + 2) := by
    apply Real.logb_pos (by norm_num)
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q.toReal]
  have hr : Real.logb 2 ((2 : ℝ)^q.toReal + 2) / (2 * q.toReal) ≤ (p.toReal)⁻¹ := by
    simpa [youngRange, hq', reciprocal] using hrange
  have hpr : 0 < p.toReal := inv_pos.mp (lt_of_lt_of_le (by positivity) hr)
  have hp' : p ≠ ⊤ := by intro h; simp [h] at hpr
  apply hasYoung_of_fourPoint hp hq hp' hq' (fourPointBound_antitone hpr _ hfour)
  apply (le_div_iff₀ hlog).mpr
  rw [div_le_iff₀ (by positivity)] at hr
  calc
    _ ≤ p.toReal * (p.toReal⁻¹ * (2 * q.toReal)) := mul_le_mul_of_nonneg_left hr hpr.le
    _ = _ := by field_simp

end BinaryFourier.YoungTensor
