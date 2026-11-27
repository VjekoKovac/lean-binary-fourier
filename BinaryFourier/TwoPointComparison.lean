module

public import BinaryFourier.TwoPoint
public import BinaryFourier.TwoPointMoment

/-! # Comparison with the ℓᵖ boundary in the radial coordinate -/

@[expose] public section

noncomputable section

open Set Real Filter Topology

namespace BinaryFourier.TwoPoint

/-- The qth power of the ℓᵖ norm of the pair (1,s). -/
def majorant (p q s : ℝ) : ℝ := (1+s^p) ^ (q/p)

def majorantD (p q s : ℝ) : ℝ := q*s^(p-1)*(1+s^p)^(q/p-1)
def majorantDD (p q s : ℝ) : ℝ :=
  q*(p-1)*s^(p-2)*(1+s^p)^(q/p-1) + q*(q-p)*(s^(p-1))^2*(1+s^p)^(q/p-2)

private theorem majorant_hasDeriv {p q s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    HasDerivAt (majorant p q) (majorantD p q s) s := by
  have hB := add_pos (show (0:ℝ)<1 by norm_num) (rpow_pos_of_pos hs p)
  convert ((hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).const_add 1).rpow_const (p := q/p)
    (Or.inl hB.ne') using 1
  · rfl
  · unfold majorantD
    field_simp

private theorem majorantD_hasDeriv {p q s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    HasDerivAt (majorantD p q) (majorantDD p q s) s := by
  have hB := add_pos (show (0:ℝ)<1 by norm_num) (rpow_pos_of_pos hs p)
  have hd := ((hasDerivAt_rpow_const (p := p-1) (Or.inl hs.ne')).const_mul q).mul
    (((hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).const_add 1).rpow_const (p := q/p-1)
      (Or.inl hB.ne'))
  convert hd using 1
  · rfl
  · unfold majorantDD
    rw [show p-1-1 = p-2 by ring, show q/p-1-1 = q/p-2 by ring]
    field_simp

/-- The residual of the radial moment equation applied to the comparison function. -/
def residual (p q s : ℝ) : ℝ :=
  s*(1-s^2)*majorantDD p q s + (1+(2*q-1)*s^2)*majorantD p q s - q^2*s*majorant p q s

private theorem residual_factor {p q s : ℝ} (hs : 0 < s) (hp : 0 < p) :
    residual p q s =
    q * (1+s^p)^(q/p-2) * s^(p+1) * phi p q (s^p)⁻¹ := by
  have hZ := rpow_pos_of_pos hs p
  have hB := add_pos (show (0:ℝ)<1 by norm_num) hZ
  have e1 : (1+s^p)^(q/p-1) = (1+s^p)^(q/p-2)*(1+s^p) := by
    convert rpow_add_one hB.ne' (q/p-2) using 2; ring
  have e2 : (1+s^p)^(q/p) = (1+s^p)^(q/p-1)*(1+s^p) := by
    convert rpow_add_one hB.ne' (q/p-1) using 2; ring
  have ez1 : s^(p-1) = s^p/s := rpow_sub_one hs.ne' p
  have ez2 : s^(p-2) = s^p/s/s := by
    rw [←ez1, ←rpow_sub_one hs.ne', show p-1-1 = p-2 by ring]
  have ez3 : ((s^p)⁻¹)^(2/p) = (s^2)⁻¹ := by
    rw [inv_rpow hZ.le, ←rpow_mul hs.le, show p*(2/p) = 2 by field_simp, rpow_two]
  unfold residual majorantDD majorantD majorant phi
  rw [e2, e1, ez1, ez2, rpow_add_one hs.ne', rpow_sub_one (inv_ne_zero hZ.ne'), ez3]
  field_simp
  ring

theorem residual_neg_of_nonpos {p q s t : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hq : 0 < q) (hsub : 1/p + 1/q < 1) (hs : 0 < s) (hst : s < t)
    (ht : t < 1) (hres : residual p q s ≤ 0) : residual p q t < 0 := by
  have hp0 : 0 < p := by linarith
  have ht0 := hs.trans hst
  have htP := rpow_pos_of_pos ht0 p
  have hS := rpow_pos_of_pos hs p
  have h1 : 1 < (t^p)⁻¹ := (one_lt_inv₀ htP).2 (rpow_lt_one ht0.le ht hp0)
  have hst' : (t^p)⁻¹ < (s^p)⁻¹ := (inv_lt_inv₀ htP hS).2 (rpow_lt_rpow hs.le hst hp0)
  have hfac (x : ℝ) (hx : 0 < x) : 0 < q*(1+x^p)^(q/p-2)*x^(p+1) :=
    mul_pos (mul_pos hq (rpow_pos_of_pos (by positivity) _)) (rpow_pos_of_pos hx _)
  rw [residual_factor hs hp0] at hres
  rw [residual_factor ht0 hp0]
  apply mul_neg_of_pos_of_neg (hfac t ht0)
  by_contra! h
  exact (not_lt_of_ge hres) (mul_pos (hfac s hs) (phi_pos_of_nonneg hp hp' hq hsub h1 hst' h))


private lemma majorant_pos {p q s : ℝ} (hs : 0 ≤ s) : 0 < majorant p q s :=
  rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg hs _)) _

private lemma majorant_cont {p q : ℝ} (hp : 0 < p) : ContinuousOn (majorant p q) (Ici 0) := by
  apply ContinuousOn.rpow_const
  · apply ContinuousOn.add continuousOn_const (continuous_rpow_const hp.le).continuousOn
  · exact fun x hx => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg hx _)).ne'

/-- The first comparison near the endpoint, using H'(0)=0 and existence of H''(0). -/
private lemma initial_dip {p q : ℝ} (hp : 1 < p) (hp' : p < 2) (hq : 0 < q)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ y ∈ Ioo 0 t, moment (q/2) y / majorant p q y < 2*π := by
  let H := moment (q/2)
  have hp0 : 0 < p := by linarith
  have hq2 : 0 ≤ q/2 := by positivity
  have h : Tendsto (fun x => deriv H x / x) (𝓝[>] 0) (𝓝 (deriv (deriv H) 0)) := by
    have hd := (differentiableAt_deriv_moment (q/2) (s := 0) ⟨by norm_num, by norm_num⟩).hasDerivAt
    simpa [slope_fun_def_field, H] using (hasDerivAt_iff_tendsto_slope_left_right.1 hd).2
  have he : Tendsto (fun x : ℝ => x^(2-p)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt, zero_rpow (sub_pos.mpr hp').ne'] using
      ((continuous_rpow_const (sub_nonneg.mpr hp'.le)).continuousAt (x := 0)).continuousWithinAt
        (s := Ioi 0)
  have hh : Tendsto (fun x : ℝ => deriv H x/x * x^(2-p)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.mul he
  have hC : ContinuousAt (fun x : ℝ => 2*π*q*(1+x^p)^(q/p-1)) 0 := by
    apply continuousAt_const.mul
    exact (continuousAt_const.add (continuous_rpow_const hp0.le).continuousAt).rpow_const
      (Or.inl (by simp [zero_rpow hp0.ne']))
  have hG : Tendsto (fun x : ℝ => 2*π*q*(1+x^p)^(q/p-1)) (𝓝[>] 0) (𝓝 (2*π*q)) := by
    simpa [ContinuousWithinAt, zero_rpow hp0.ne'] using hC.continuousWithinAt (s := Ioi 0)
  have hev := hh.eventually_lt hG (by positivity)
  obtain ⟨δ, hδ, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hδ ht.1)
  have hyt := hy'.trans_le (min_le_right _ _)
  have hyδ := hy'.trans_le (min_le_left _ _)
  refine ⟨y, ⟨hy, hyt⟩, (div_lt_iff₀ (majorant_pos hy.le)).2 ?_⟩
  let f := fun x => H x - 2*π*majorant p q x
  have hfc : ContinuousOn f (Icc 0 y) :=
    (continuous_moment hq2).continuousOn.sub (continuousOn_const.mul
      ((majorant_cont hp0).mono Icc_subset_Ici_self))
  obtain ⟨z, hz, hder⟩ := exists_hasDerivAt_eq_slope f
    (fun x => deriv H x - 2*π*majorantD p q x) hy hfc
    (fun x hx => (differentiableAt_moment _ ⟨by linarith [hx.1], hx.2.trans (hyt.trans ht.2)⟩).hasDerivAt.sub
      ((majorant_hasDeriv hp0 hx.1).const_mul (2*π)))
  have hpt := hbound (show z ∈ Ioo 0 δ from ⟨hz.1, hz.2.trans hyδ⟩)
  change deriv H z/z*z^(2-p) < 2*π*q*(1+z^p)^(q/p-1) at hpt
  have heq : z^(2-p)* z^(p-1) = z := by
    rw [← rpow_add hz.1, show 2-p+(p-1) = 1 by ring, rpow_one]
  have hm := mul_lt_mul_of_pos_right hpt (rpow_pos_of_pos hz.1 (p-1))
  rw [mul_assoc, heq, div_mul_cancel₀ _ hz.1.ne'] at hm
  have hneg : deriv H z - 2*π*majorantD p q z < 0 := by unfold majorantD; nlinarith only [hm]
  rw [hder] at hneg
  have hlt := (div_lt_iff₀ (sub_pos.mpr hy)).mp hneg
  dsimp [f,H] at hlt
  simpa [majorant, zero_rpow hp0.ne'] using (show moment (q/2) y < 2*π*majorant p q y +
    (moment (q/2) 0 - 2*π*majorant p q 0) by linarith)


/-- The sharp scalar comparison. At fixed real exponents in the curved part
of the range the constant pair (s = 1) controls all pairs 0 ≤ s ≤ 1. -/
theorem moment_le_of_endpoint {p q : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hq : 0 < q) (hsub : 1/p + 1/q < 1)
    (hend : moment (q/2) 1 ≤ 2*π*2^(q/p)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    moment (q/2) s ≤ 2*π*majorant p q s := by
  have hp0 : 0 < p := by linarith
  let H := moment (q/2)
  let G := majorant p q
  let R := fun t => H t / G t
  let a := fun t : ℝ => t*(1-t^2)
  let b := fun t : ℝ => 1+(2*q-1)*t^2
  have dH {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) := differentiableAt_moment (q/2)
    (show x ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hx.1], hx.2⟩)
  have ddH {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) := differentiableAt_deriv_moment (q/2)
    (show x ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hx.1], hx.2⟩)
  have dR {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ R x :=
    (dH hx).div (majorant_hasDeriv hp0 hx.1).differentiableAt (majorant_pos hx.1.le).ne'
  have dR_formula {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      deriv R x = (deriv H x * G x - H x * majorantD p q x) / (G x)^2 :=
    ((dH hx).hasDerivAt.div (majorant_hasDeriv hp0 hx.1) (majorant_pos hx.1.le).ne').deriv
  have ddR {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (deriv R) x := by
    have hgen : deriv R =ᶠ[𝓝 x] fun t => (deriv H t * G t - H t * majorantD p q t) / (G t)^2 :=
      by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using dR_formula ht
    have dG := (majorant_hasDeriv (q := q) hp0 hx.1).differentiableAt
    exact ((((ddH hx).mul dG).sub ((dH hx).mul (majorantD_hasDeriv hp0 hx.1).differentiableAt)).div
      (dG.pow 2) (pow_ne_zero 2 (majorant_pos hx.1.le).ne')).congr_of_eventuallyEq hgen
  have hprod {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : H =ᶠ[𝓝 x] fun t => R t * G t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (div_mul_cancel₀ _ (majorant_pos ht.1.le).ne').symm
  have hfirst {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      deriv H x = deriv R x * G x + R x * majorantD p q x :=
    (hprod hx).deriv_eq.trans (((dR hx).hasDerivAt.mul (majorant_hasDeriv hp0 hx.1)).deriv)
  have hode (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (a x*G x) * deriv (deriv R) x + (2*a x*majorantD p q x + b x*G x)*deriv R x
      + residual p q x * R x = 0 := by
    have hfirst' : deriv H =ᶠ[𝓝 x] fun t => deriv R t * G t + R t * majorantD p q t :=
      by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using hfirst ht
    have hdd := hfirst'.deriv_eq.trans ((((ddR hx).hasDerivAt.mul (majorant_hasDeriv hp0 hx.1)).add
      ((dR hx).hasDerivAt.mul (majorantD_hasDeriv hp0 hx.1))).deriv)
    have he := moment_ode (q/2) (show x ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hx.1], hx.2⟩)
    change x*(1-x^2)*deriv (deriv H) x + (1+(4*(q/2)-1)*x^2)*deriv H x -
      4*(q/2)^2*x*H x = 0 at he
    rw [hdd,hfirst hx,(hprod hx).eq_of_nhds] at he
    dsimp [a,b,residual,G] at *
    linear_combination he
  have hR : R s ≤ 2*π := by
    apply ode_maximum_of_crossing (L := 1) (a := fun x => a x*G x)
      (b := fun x => 2*a x*majorantD p q x + b x*G x) (c := residual p q)
      (fun _ _ => residual_neg_of_nonpos hp hp' hq hsub) _ _ _ hode _ _ _ hs
    · exact (continuous_moment (by positivity : 0 ≤ q/2)).continuousOn.div
        ((majorant_cont hp0).mono Icc_subset_Ici_self) (fun x hx => (majorant_pos hx.1).ne')
    · intro x hx
      exact mul_pos (mul_pos hx.1 (by nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith [hx.1] : 0 < 1+x)])) (majorant_pos hx.1.le)
    · intro x hx
      exact div_pos (moment_pos _ ⟨by linarith [hx.1], hx.2⟩) (majorant_pos hx.1.le)
    · simp [R,H,G,majorant,zero_rpow hp0.ne']
    · apply (div_le_iff₀ (majorant_pos zero_le_one)).2
      simpa [H,G,majorant,one_add_one_eq_two] using hend
    · exact fun _ ht => initial_dip hp hp' hq ht
  exact (div_le_iff₀ (majorant_pos hs.1)).1 hR

end BinaryFourier.TwoPoint
