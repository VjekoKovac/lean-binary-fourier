module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# The differential equation for a two-point Fourier moment

In Section 4 of arXiv:2507.01359v1 the moment is expressed using a Legendre
function. We obtain the same radial differential equation directly, by two
differentiations under the integral and integration of a periodic derivative.
The parameter is the ratio of the smaller to the larger coefficient.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology Real

namespace BinaryFourier.TwoPoint

/-- Squared modulus of `1 + s exp(i t)`. -/
def kernel (s t : ℝ) : ℝ := 1 + 2*s*cos t + s^2

/-- Radial two-point moment, using angle from 0 to 2π (unnormalized). -/
def moment (k s : ℝ) : ℝ := ∫ t in 0..2*π, kernel s t ^ k

private def first (k s t : ℝ) := 2*k*(s+cos t)*kernel s t^(k-1)
private def second (k s t : ℝ) :=
  2*k*kernel s t^(k-1) + 4*k*(k-1)*(s+cos t)^2*kernel s t^(k-2)
private def flux (k s t : ℝ) := sin t * kernel s t^(k-1)
private def fluxPrime (k s t : ℝ) :=
  cos t * kernel s t^(k-1) - 2*s*(k-1)*(sin t)^2*kernel s t^(k-2)

private lemma kernel_pos {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (t : ℝ) : 0 < kernel s t := by
  unfold kernel
  rcases le_or_gt 0 s with hn | hn
  · nlinarith [mul_nonneg hn (show 0 ≤ cos t + 1 by linarith [neg_one_le_cos t]),
      sq_pos_of_pos (sub_pos.mpr hs.2)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) (sub_nonneg.mpr (cos_le_one t)),
      sq_pos_of_pos (show 0 < 1+s by linarith [hs.1])]

private lemma polar_deriv (s t : ℝ) :
    HasDerivAt (kernel · t) (2*(s+cos t)) s := by
  unfold kernel
  convert (((hasDerivAt_id s).const_mul 2).mul_const (cos t)).const_add 1 |>.add
    ((hasDerivAt_id s).pow 2) using 1
  · rfl
  · simp; ring

private lemma first_deriv (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun x => kernel x t ^ k) (first k s t) s := by
  convert (polar_deriv s t).rpow_const (p := k) (Or.inl (kernel_pos hs t).ne') using 1
  unfold first
  ring

private lemma second_deriv (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (first k · t) (second k s t) s := by
  have hd := (((hasDerivAt_id s).add_const (cos t)).const_mul (2*k)).mul
    ((polar_deriv s t).rpow_const (p := k-1) (Or.inl (kernel_pos hs t).ne'))
  convert hd using 1
  · rfl
  · unfold second
    rw [show k-1-1 = k-2 by ring]
    dsimp
    ring

private lemma flux_deriv (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (flux k s) (fluxPrime k s t) t := by
  have hd : HasDerivAt (kernel s) (-2*s*sin t) t := by
    convert (((hasDerivAt_cos t).const_mul (2*s)).const_add 1).add_const (s^2) using 1
    · rfl
    · ring
  convert (hasDerivAt_sin t).mul (hd.rpow_const (p := k-1) (Or.inl (kernel_pos hs t).ne')) using 1
  · rfl
  · unfold fluxPrime
    rw [show k-1-1 = k-2 by ring]
    ring

private lemma compactParamDeriv {F D : ℝ → ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hc : ∀ x ∈ Ioo (-1 : ℝ) 1, Continuous (F x))
    (hdc : ContinuousOn (Function.uncurry D) ((Ioo (-1) 1) ×ˢ (Set.univ : Set ℝ)))
    (hd : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t, HasDerivAt (F · t) (D x t) x) :
    HasDerivAt (fun x => ∫ t in 0..2*π, F x t) (∫ t in 0..2*π, D s t) s := by
  let J := Icc ((s-1)/2) ((1+s)/2)
  have hsub : J ⊆ Ioo (-1) 1 := fun x hx => ⟨by linarith [hs.1, hx.1], by linarith [hs.2, hx.2]⟩
  have hJ : J ∈ 𝓝 s := Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  let K := J ×ˢ uIcc 0 (2*π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  have hcont : ContinuousOn (fun z : ℝ × ℝ => ‖D z.1 z.2‖) K :=
    hdc.norm.mono (fun _ h => ⟨hsub h.1, trivial⟩)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont
  have hcd : Continuous (D s) := by
    apply continuousOn_univ.mp
    exact hdc.comp (f := fun t : ℝ => (s,t)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hs, trivial⟩)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ : ℝ => C) hJ ?_ ((hc s hs).intervalIntegrable _ _)
    hcd.aestronglyMeasurable ?_ (intervalIntegrable_const) ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact (hc x hx).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht x hx => hC ⟨(x,t), ⟨hx, uIoc_subset_uIcc ht⟩, rfl⟩
  · exact Eventually.of_forall fun t _ x hx => hd x (hsub hx) t

private lemma kcontinuousOn (k : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => kernel z.1 z.2 ^ k) ((Ioo (-1) 1) ×ˢ (univ : Set ℝ)) := by
  apply ContinuousOn.rpow_const
  · unfold kernel; fun_prop
  · intro z hz
    exact Or.inl (kernel_pos hz.1 z.2).ne'

private lemma kcontinuous (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    Continuous (fun t => kernel s t ^ k) := by
  apply Continuous.rpow_const
  · unfold kernel; fun_prop
  · exact fun t => Or.inl (kernel_pos hs t).ne'

private lemma firstCont (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : Continuous (first k s) :=
  (continuous_const.mul (continuous_const.add continuous_cos)).mul (kcontinuous (k-1) hs)

private lemma firstContOn (k : ℝ) :
    ContinuousOn (Function.uncurry (first k)) ((Ioo (-1) 1) ×ˢ (univ : Set ℝ)) :=
  (continuousOn_const.mul (continuous_fst.continuousOn.add (continuous_cos.comp continuous_snd).continuousOn)).mul
    (kcontinuousOn (k-1))

private lemma secondContOn (k : ℝ) :
    ContinuousOn (Function.uncurry (second k)) ((Ioo (-1) 1) ×ˢ (univ : Set ℝ)) :=
  (continuousOn_const.mul (kcontinuousOn (k-1))).add
    ((continuousOn_const.mul ((continuous_fst.continuousOn.add
      (continuous_cos.comp continuous_snd).continuousOn).pow 2)).mul (kcontinuousOn (k-2)))

private lemma secondCont (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : Continuous (second k s) :=
  (continuous_const.mul (kcontinuous (k-1) hs)).add
    ((continuous_const.mul ((continuous_const.add continuous_cos).pow 2)).mul (kcontinuous (k-2) hs))

private lemma moment_deriv (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (moment k) (∫ t in 0..2*π, first k s t) s :=
  compactParamDeriv hs (fun _ hx => kcontinuous k hx) (firstContOn k) (fun _ hx => first_deriv k hx)

private lemma moment_second (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv (moment k)) s = ∫ t in 0..2*π, second k s t := by
  have hd : deriv (moment k) =ᶠ[𝓝 s] fun x => ∫ t in 0..2*π, first k x t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact (moment_deriv k hx).deriv
  rw [hd.deriv_eq]
  exact (compactParamDeriv hs (fun _ hx => firstCont k hx) (secondContOn k)
    (fun _ hx => second_deriv k hx)).deriv

private lemma flux_identity (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    s*(1-s^2)*second k s t + (1+(4*k-1)*s^2)*first k s t - 4*k^2*s*(kernel s t)^k =
      2*k*(1-s^2)*fluxPrime k s t := by
  unfold first second fluxPrime
  have hK := kernel_pos hs t
  have hfirst : kernel s t ^ (k-1) = kernel s t ^ (k-2) * kernel s t := by
    convert Real.rpow_add_one hK.ne' (k-2) using 2; ring
  have htop : kernel s t ^ k = kernel s t ^ (k-1) * kernel s t := by
    convert Real.rpow_add_one hK.ne' (k-1) using 2; ring
  rw [htop, hfirst]
  have h : (sin t)^2 = 1-(cos t)^2 := by linarith [sin_sq_add_cos_sq t]
  rw [h]
  unfold kernel
  ring

/-- The moment is twice differentiable throughout the open interval (-1,1). -/
theorem differentiableAt_deriv_moment (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (moment k)) s := by
  have hd : deriv (moment k) =ᶠ[𝓝 s] fun x => ∫ t in 0..2*π, first k x t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    exact (moment_deriv k hx).deriv
  exact (compactParamDeriv hs (fun _ hx => firstCont k hx) (secondContOn k)
    (fun _ hx => second_deriv k hx)).differentiableAt.congr_of_eventuallyEq hd

theorem differentiableAt_moment (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (moment k) s := (moment_deriv k hs).differentiableAt

@[simp] theorem moment_zero (k : ℝ) : moment k 0 = 2*π := by simp [moment, kernel]

@[simp] theorem deriv_moment_zero (k : ℝ) : deriv (moment k) 0 = 0 := by
  rw [(moment_deriv k (s := 0) ⟨by norm_num, by norm_num⟩).deriv]
  simp [first, kernel, intervalIntegral.integral_const_mul, integral_cos]

theorem continuous_moment {k : ℝ} (hk : 0 ≤ k) : Continuous (moment k) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun z : ℝ × ℝ => kernel z.1 z.2 ^ k)
  apply Continuous.rpow_const _ (fun _ => Or.inr hk)
  unfold kernel
  fun_prop

theorem moment_pos (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < moment k s := by
  exact intervalIntegral.intervalIntegral_pos_of_pos ((kcontinuous k hs).intervalIntegrable _ _)
    (fun t => rpow_pos_of_pos (kernel_pos hs t) k) (by positivity)

/-- The exact radial equation for the two-point Fourier moment. -/
theorem moment_ode (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    s*(1-s^2)*deriv (deriv (moment k)) s + (1+(4*k-1)*s^2)*deriv (moment k) s
      - 4*k^2*s*moment k s = 0 := by
  rw [moment_second k hs, (moment_deriv k hs).deriv]
  unfold moment
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add (f := fun t => s*(1-s^2)*second k s t)
    (g := fun t => (1+(4*k-1)*s^2)*first k s t)
    ((continuous_const.mul (secondCont k hs)).intervalIntegrable _ _)
    ((continuous_const.mul (firstCont k hs)).intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_sub (f := fun t => s*(1-s^2)*second k s t + (1+(4*k-1)*s^2)*first k s t)
    (g := fun t => 4*k^2*s*kernel s t^k)
    (((continuous_const.mul (secondCont k hs)).add
      (continuous_const.mul (firstCont k hs))).intervalIntegrable _ _)
    ((continuous_const.mul (kcontinuous k hs)).intervalIntegrable _ _)]
  simp_rw [flux_identity k hs, intervalIntegral.integral_const_mul]
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*π)
    (fun t _ => flux_deriv k hs t)
    (((continuous_cos.mul (kcontinuous (k-1) hs)).sub
      ((continuous_const.mul (continuous_sin.pow 2)).mul (kcontinuous (k-2) hs))).intervalIntegrable _ _)
  rw [hd]
  simp [flux]

end BinaryFourier.TwoPoint
