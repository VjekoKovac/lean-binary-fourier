module

public import BinaryFourier.Fourier
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic

/-! # Tensorization of the two-point Fourier estimate
Section 3.2 of Crmarić–Kovač–Shiraki proceeds by slicing the binary array,
then applying Fubini and Minkowski with exponent q/p. -/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace BinaryFourier

local instance (d : ℕ) : IsProbabilityMeasure (haar d) := by unfold haar; infer_instance

/-- The complex two-coefficient estimate, in moment form for finite exponents. -/
def FourierTwoPointBound (p q : ℝ) : Prop :=
  ∀ a b : ℂ, (∫⁻ t : UnitAddCircle, ‖a + b * fourier (-1) t‖ₑ ^ q ∂AddCircle.haarAddCircle)
    ≤ (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) ^ (q / p)

private theorem cube_sum_split {d : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Cube (d+1) → M) :
    ∑ v, f v = (∑ x : Cube d, f (Fin.cons 0 x)) + ∑ x : Cube d, f (Fin.cons 1 x) := by
  let e := Fin.consEquiv (n := d) (fun _ => Fin 2)
  rw [← e.sum_comp f, Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

private theorem synthesis_split {d : ℕ} (f : Cube (d+1) → ℂ) (t : Torus (d+1)) :
    synthesis f t =
      synthesis (fun x => f (Fin.cons 0 x)) (Fin.tail t) +
      synthesis (fun x => f (Fin.cons 1 x)) (Fin.tail t) * fourier (-1) (t 0) := by
  simp only [synthesis, cube_sum_split (d := d) (fun x => f x * mFourier (-(embed x)) t),
    Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro x _
  · simp [mFourier, embed, Fin.prod_univ_succ, Fin.tail]
  · simp [mFourier, embed, Fin.prod_univ_succ, Fin.tail]
    ring

private theorem moment_minkowski {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {u v : X → ℝ≥0∞} (hu : Measurable u)
    (hv : Measurable v) :
    (∫⁻ x, (u x ^ p + v x ^ p) ^ (q/p) ∂μ) ≤
    ((∫⁻ x, u x ^ q ∂μ) ^ (p/q) + (∫⁻ x, v x ^ q ∂μ) ^ (p/q)) ^ (q/p) := by
  let r := q / p
  have hr : 1 ≤ r := (one_le_div hp).mpr hpq
  have hr₀ := zero_lt_one.trans_le hr
  have hr' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by exact_mod_cast ENNReal.ofReal_le_ofReal hr
  let U (x : X) := u x ^ p
  let V (x : X) := v x ^ p
  have hU : Measurable U := hu.pow_const _
  have hV : Measurable V := hv.pow_const _
  have h := eLpNorm_add_le (μ := μ) (f := U) (g := V) hr'
  have hne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr₀).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top
    (hU.add hV).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hU.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hV.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr₀.le] at h
  have hpr : p * r = q := by dsimp [r]; field_simp
  simp only [U, V, Pi.add_apply, eNorm_eq_self, ← ENNReal.rpow_mul, hpr] at h
  rw [one_div, ENNReal.rpow_inv_le_iff hr₀] at h
  simpa only [r, inv_div] using h

private theorem integrate_head {d : ℕ}
    (H : UnitAddCircle × Torus d → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ t : Torus (d+1), H (t 0, Fin.tail t) ∂haar (d+1)) =
      ∫⁻ u : Torus d, ∫⁻ s : UnitAddCircle, H (s,u) ∂AddCircle.haarAddCircle ∂haar d := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) 0
  have hmp : MeasurePreserving e (haar (d+1)) (AddCircle.haarAddCircle.prod (haar d)) :=
    measurePreserving_piFinSuccAbove (fun _ => AddCircle.haarAddCircle) 0
  have he (t : Torus (d+1)) : e t = (t 0, Fin.tail t) := by
    ext i
    · rfl
    · dsimp [e, MeasurableEquiv.piFinSuccAbove, Fin.tail]
      simp
      rfl
  simp_rw [← he]
  exact (hmp.lintegral_comp hH).trans (lintegral_prod_symm H hH.aemeasurable)

private theorem synthesis_moment_tensor {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (h2 : FourierTwoPointBound p q) (d : ℕ) (f : Cube d → ℂ) :
    (∫⁻ t, ‖synthesis f t‖ₑ ^ q ∂haar d) ≤ (∑ x, ‖f x‖ₑ ^ p) ^ (q/p) := by
  induction d with
  | zero =>
    simp [synthesis, mFourier, haar, ← ENNReal.rpow_mul, show p * (q/p) = q by field_simp]
  | succ d ih =>
    let A (u : Torus d) := synthesis (fun x => f (Fin.cons 0 x)) u
    let B (u : Torus d) := synthesis (fun x => f (Fin.cons 1 x)) u
    have hA : Continuous A := synthesis_continuous _
    have hB : Continuous B := synthesis_continuous _
    let H (z : UnitAddCircle × Torus d) := ‖A z.2+B z.2*fourier (-1) z.1‖ₑ ^ q
    have hH : Measurable H :=
      ((hA.comp continuous_snd).add ((hB.comp continuous_snd).mul
      ((fourier (-1)).continuous.comp continuous_fst))).eNorm.measurable.pow_const _
    have h1 (u : Torus d) : (∫⁻ s : UnitAddCircle, H (s,u) ∂AddCircle.haarAddCircle) ≤
        (‖A u‖ₑ ^ p + ‖B u‖ₑ ^ p) ^ (q/p) := h2 (A u) (B u)
    have hstep (t : Torus (d+1)) : ‖synthesis f t‖ₑ ^ q = H (t 0, Fin.tail t) := by
      rw [synthesis_split]
    simp_rw [hstep]
    rw [integrate_head H hH]
    apply (lintegral_mono h1).trans
    apply (moment_minkowski (haar d) hp hpq hA.eNorm.measurable hB.eNorm.measurable).trans
    rw [cube_sum_split]
    have ht : 0 < q := hp.trans_le hpq
    have hcancel (c : ℝ≥0∞) : (c ^ (q/p)) ^ (p/q) = c := by
      rw [← ENNReal.rpow_mul, show q/p*(p/q) = 1 by field_simp, ENNReal.rpow_one]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply add_le_add
    · exact (ENNReal.rpow_le_rpow (ih (fun x => f (Fin.cons 0 x))) (by positivity)).trans_eq
        (hcancel _)
    · exact (ENNReal.rpow_le_rpow (ih (fun x => f (Fin.cons 1 x))) (by positivity)).trans_eq
        (hcancel _)

/-- For `0 < p ≤ q < ∞` the complex one-circle moment estimate suffices in every
positive dimension. -/
theorem hasSynthesis_of_twoPoint {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ⊤)
    (h2 : FourierTwoPointBound p.toReal q.toReal) : HasSynthesis p q := by
  intro d _ f
  have hpf := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq)).ne
  have hpr := ENNReal.toReal_pos hp.ne' hpf
  have hqr := ENNReal.toReal_pos (hp.trans_le hpq).ne' hq
  have h := synthesis_moment_tensor hpr (ENNReal.toReal_mono hq hpq) h2 d f
  rw [cubeNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (hp.trans_le hpq).ne' hq
    (synthesis_continuous _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hpf (measurable_of_countable _).aestronglyMeasurable,
    lintegral_count, tsum_fintype, one_div q.toReal, ENNReal.rpow_inv_le_iff hqr,
    ← ENNReal.rpow_mul]
  simpa [one_div, div_eq_inv_mul] using h

end BinaryFourier
