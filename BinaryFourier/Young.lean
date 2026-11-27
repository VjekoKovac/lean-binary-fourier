module

public import BinaryFourier.Definitions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-!
# The one-dimensional obstruction for binary Young convolution

For the indicators of the two-point set the convolution has values `1, 2, 1`.
Writing `a` for the reciprocal input exponent, the following lemmas translate
its norm bound into the necessary range in Theorem 6 of Crmarić–Kovač–Shiraki.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace BinaryFourier

/-- The logarithmic form of the indicator test for finite positive output exponent. -/
theorem young_indicator_test_finite_iff (a q : ℝ) (hq : 0 < q) :
    ((2 : ℝ) ^ q + 2) ^ (1 / q) ≤ 2 ^ a * 2 ^ a ↔
      Real.logb 2 (2 ^ q + 2) / (2 * q) ≤ a := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hpos : 0 < (2 : ℝ) ^ q + 2 := by positivity
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [← Real.logb_le_logb htwo (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos (by norm_num) _),
    Real.logb_rpow_eq_mul_logb_of_pos hpos, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [div_le_iff₀ (by positivity : 0 < 2 * q)]
  constructor <;> intro h
  · field_simp at h
    linarith
  · rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hq]
    linarith

/-- At the infinite output exponent the middle coefficient of the convolution is its maximum. -/
theorem young_indicator_test_top_iff (a : ℝ) :
    (2 : ℝ) ≤ 2 ^ a * 2 ^ a ↔ 1 / 2 ≤ a := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc
    (2 : ℝ) ≤ 2 ^ (a + a) ↔ (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ (a + a) := by rw [Real.rpow_one]
    _ ↔ 1 ≤ a + a := Real.rpow_le_rpow_left_iff (by norm_num)
    _ ↔ 1 / 2 ≤ a := by constructor <;> intro h <;> linarith

/-- A sum over one-coordinate tuples is a sum over their coordinate. -/
theorem sum_single_coord {α M : Type*} [Fintype α] [AddCommMonoid M]
    (F : (Fin 1 → α) → M) : ∑ x, F x = ∑ t, F (fun _ => t) := by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) α)
  intro x
  congr 1
  funext i
  exact congrArg x (Subsingleton.elim _ _)

/-- The convolution of the two binary indicators is the vector `(1,2,1)`. -/
theorem young_indicator_convolution (z : SumCube 1) :
    convolution (fun _ : Cube 1 => 1) (fun _ => 1) z = if z 0 = 1 then 2 else 1 := by
  have unique_coord : ∀ (i : Fin 1), z i = z 0 := fun i => congrArg z (Subsingleton.elim _ _)
  simp only [convolution, sum_single_coord, unique_coord, forall_const, one_mul]
  generalize z 0 = n
  fin_cases n <;> simp only [Fin.sum_univ_two] <;> norm_num

private theorem eNorm_complex_two : ‖(2 : ℂ)‖ₑ = 2 := by
  rw [← ofReal_norm]
  norm_num

/-- The counting norm of the indicator of the whole one-dimensional input cube. -/
theorem cubeNorm_one_indicator {p : ℝ≥0∞} (hp : p ≠ 0) :
    cubeNorm p (fun _ : Cube 1 => 1) = (2 : ℝ≥0∞) ^ reciprocal p := by
  rw [cubeNorm, eLpNorm_const _ hp (NeZero.ne _)]
  simp [reciprocal, Measure.count_apply_finite, Fintype.card_pi, one_div]

private theorem cubeNorm_indicator_convolution {q : ℝ≥0∞} (hq : q ≠ 0) (hq' : q ≠ ⊤) :
    cubeNorm q (convolution (fun _ : Cube 1 => 1) (fun _ => 1)) =
      ((2 : ℝ≥0∞) ^ q.toReal + 2) ^ (1 / q.toReal) := by
  rw [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq' (by fun_prop), lintegral_count,
    tsum_fintype, sum_single_coord]
  norm_num [Fin.sum_univ_three, young_indicator_convolution, eNorm_complex_two]
  congr 1
  ring

/-- The necessary half of Theorem 6, including either exponent at infinity. -/
theorem hasYoung_imp_youngRange {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : HasYoung p q) : youngRange p q := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have htest := h 1 (by decide) (fun _ => 1) (fun _ => 1)
  rw [cubeNorm_one_indicator hp0] at htest
  have hrhs : (2 : ℝ≥0∞) ^ reciprocal p * 2 ^ reciprocal p ≠ ⊤ := by finiteness
  by_cases hqt : q = ⊤
  · subst q
    simp only [youngRange, ite_true]
    apply (young_indicator_test_top_iff _).mp
    have hmid : (2 : ℝ≥0∞) ≤ cubeNorm ⊤ (convolution (fun _ : Cube 1 => 1) (fun _ => 1)) := by
      rw [cubeNorm, eLpNorm_exponent_top (by fun_prop), eLpNormEssSup, essSup_count]
      exact le_trans (le_of_eq (by norm_num [young_indicator_convolution, eNorm_complex_two] :
        (2 : ℝ≥0∞) = ‖convolution (fun _ : Cube 1 => 1) (fun _ => 1) (fun _ => 1)‖ₑ))
        (le_iSup_of_le (fun _ => 1) le_rfl)
    simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using ENNReal.toReal_mono hrhs (hmid.trans htest)
  · simp only [youngRange, ite_eq_right hqt]
    apply (young_indicator_test_finite_iff _ _ (ENNReal.toReal_pos hq0 hqt)).mp
    rw [cubeNorm_indicator_convolution hq0 hqt] at htest
    have hsum := ENNReal.toReal_add (a := (2 : ℝ≥0∞) ^ q.toReal) (b := 2) (by finiteness) (by finiteness)
    simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hsum] using
      ENNReal.toReal_mono hrhs htest

end BinaryFourier
