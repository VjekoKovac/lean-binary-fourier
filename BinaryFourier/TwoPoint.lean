module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Tactic

/-!
# The sign change in the two-point Hausdorff–Young argument

Section 4 of Crmarić–Kovač–Shiraki, arXiv:2507.01359v1, uses the function
`φ(y) = p y^(2/p) + q y^(2/p-1) - q y - p`. We prove the strict sign
implication required at the stationary points of the normalized integral.
The calculus tools, including the mean value theorem and the derivative
of real powers, are from mathlib.
-/

@[expose] public section

noncomputable section

open Set

namespace BinaryFourier.TwoPoint

/-- Auxiliary function arising from the zeroth-order coefficient in the ODE. -/
def phi (p q y : ℝ) : ℝ :=
  p * y ^ (2 / p) + q * y ^ (2 / p - 1) - q * y - p

/-- The derivative of `phi` on the positive half-line. -/
def phiPrime (p q y : ℝ) : ℝ :=
  2 * y ^ (2 / p - 1) + q * (2 / p - 1) * y ^ (2 / p - 2) - q

theorem hasDerivAt_phi {p q y : ℝ} (hp : 0 < p) (hy : 0 < y) :
    HasDerivAt (phi p q) (phiPrime p q y) y := by
  have hd := (((Real.hasDerivAt_rpow_const (x := y) (p := 2/p) (Or.inl hy.ne')).const_mul p).add
    ((Real.hasDerivAt_rpow_const (x := y) (p := 2/p-1) (Or.inl hy.ne')).const_mul q)).sub
    ((hasDerivAt_id y).const_mul q)
  convert hd.sub_const p using 1
  · rfl
  · dsimp [phiPrime]
    rw [show 2/p-1-1 = 2/p-2 by ring]
    field_simp

/-- The factorization shows that the sign of the second derivative is
the sign of an increasing affine function. -/
theorem hasDerivAt_phiPrime {p q y : ℝ} (hy : 0 < y) :
    HasDerivAt (phiPrime p q)
      ((2/p-1) * y ^ (2/p-3) * (2*y + q*(2/p-2))) y := by
  have hd := ((Real.hasDerivAt_rpow_const (x := y) (p := 2/p-1)
    (Or.inl hy.ne')).const_mul 2).add ((Real.hasDerivAt_rpow_const (x := y)
    (p := 2/p-2) (Or.inl hy.ne')).const_mul (q * (2/p-1)))
  convert hd.sub_const q using 1
  · rfl
  · rw [show 2/p-2-1 = 2/p-3 by ring,
        show 2/p-1-1 = (2/p-3)+1 by ring, Real.rpow_add_one hy.ne']
    ring

private lemma positiveIntervalMVT {f d : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (d x) x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ x ∈ Ioo a b, d x = (f b - f a) / (b-a) :=
  exists_hasDerivAt_eq_slope f d hab
    (fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (ha.trans hx.1))

/-- After becoming nonnegative to the right of 1, `phi` is strictly
positive at every larger point. This also excludes a stationary zero
being counted twice in an intermediate-value argument. -/
theorem phi_pos_of_nonneg {p q u v : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hq : 0 < q) (hsub : 1 / p + 1 / q < 1)
    (hu : 1 < u) (huv : u < v) (hfu : 0 ≤ phi p q u) : 0 < phi p q v := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 2 / p - 1 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ hp0).2 (by linarith)
  have hf1 : phi p q 1 = 0 := by simp [phi]
  have hd1 : phiPrime p q 1 < 0 := by
    simp only [phiPrime, Real.one_rpow, mul_one]
    have H := mul_lt_mul_of_pos_right hsub hq
    field_simp [hp0.ne', hq.ne'] at H ⊢
    nlinarith
  by_contra! hfv
  obtain ⟨a, ha, hfa⟩ := positiveIntervalMVT (fun x hx => hasDerivAt_phi (q := q) hp0 hx)
    zero_lt_one hu
  obtain ⟨b, hb, hfb⟩ := positiveIntervalMVT (fun x hx => hasDerivAt_phi (q := q) hp0 hx)
    (zero_lt_one.trans hu) huv
  have hda : 0 ≤ phiPrime p q a := by
    rw [hfa, hf1, sub_zero]
    exact div_nonneg hfu (sub_nonneg.mpr hu.le)
  have hdb : phiPrime p q b ≤ 0 := by
    rw [hfb]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr huv.le)
  obtain ⟨r, hrmem, hfr⟩ :=
    positiveIntervalMVT (fun x hx => hasDerivAt_phiPrime (p := p) (q := q) hx) zero_lt_one ha.1
  have hab := ha.2.trans hb.1
  obtain ⟨s, hsmem, hfs⟩ :=
    positiveIntervalMVT (fun x hx => hasDerivAt_phiPrime (p := p) (q := q) hx)
    (zero_lt_one.trans ha.1) hab
  have hrpos := zero_lt_one.trans hrmem.1
  have hspos := (zero_lt_one.trans ha.1).trans hsmem.1
  have hpos : 0 < (2/p-1) * r ^ (2/p-3) * (2*r + q*(2/p-2)) := by
    rw [hfr]
    exact div_pos (by linarith) (sub_pos.mpr ha.1)
  have hnonpos : (2/p-1) * s ^ (2/p-3) * (2*s + q*(2/p-2)) ≤ 0 := by
    rw [hfs]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hab.le)
  have hrsgn := pos_of_mul_pos_right hpos (mul_pos hr (Real.rpow_pos_of_pos hrpos _)).le
  have hssgn := nonpos_of_mul_nonpos_right hnonpos (mul_pos hr (Real.rpow_pos_of_pos hspos _))
  linarith [hrmem.2, hsmem.1]


/-- The zeroth-order coefficient in the differential equation for the normalized moment. -/
def coeffC (p q x : ℝ) : ℝ :=
  q * (1-x)^(2/p) * x * (p*(1-x) + q*x) - q*x^(2/p)*(1-x)*(p*x + q*(1-x))

theorem coeffC_factor {p q x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    coeffC p q x = q * x^(2/p) * x^2 * ((1-x)/x) * phi p q ((1-x)/x) := by
  let y := (1-x)/x
  have hy : 0 < y := div_pos (sub_pos.mpr hx') hx
  have hxy : 1-x = y*x := (div_mul_cancel₀ _ hx.ne').symm
  change coeffC p q x = q*x^(2/p)*x^2*y*phi p q y
  unfold coeffC phi
  rw [hxy, Real.mul_rpow hy.le hx.le, Real.rpow_sub_one hy.ne']
  field_simp
  ring

/-- The ODE coefficient cannot return to zero after becoming nonpositive. -/
theorem coeffC_neg_of_nonpos {p q x z : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hq : 0 < q) (hsub : 1/p + 1/q < 1) (hx : 0 < x) (hxz : x < z)
    (hz : z < 1/2) (hc : coeffC p q x ≤ 0) : coeffC p q z < 0 := by
  have hz0 := hx.trans hxz
  have hz1 : z < 1 := by linarith
  have hx1 := hxz.trans hz1
  have yr : 1 < (1-z)/z := (lt_div_iff₀ hz0).2 (by linarith)
  have yord : (1-z)/z < (1-x)/x := (div_lt_div_iff₀ hz0 hx).2 (by nlinarith)
  rw [coeffC_factor hx hx1] at hc
  rw [coeffC_factor hz0 hz1]
  have hpre (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      0 < q*t^(2/p)*t^2*((1-t)/t) :=
    mul_pos (mul_pos (mul_pos hq (Real.rpow_pos_of_pos ht0 _)) (sq_pos_of_pos ht0))
      (div_pos (sub_pos.mpr ht1) ht0)
  apply mul_neg_of_pos_of_neg (hpre z hz0 hz1)
  by_contra! h
  exact (not_lt_of_ge hc) (mul_pos (hpre x hx hx1)
    (phi_pos_of_nonneg hp hp' hq hsub yr yord h))

open Filter Topology

private lemma second_eq_zero_of_both_extrema {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMin f x) (hM : IsLocalMax f x) : deriv (deriv f) x = 0 := by
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hm, hM] with y hy hy'
    exact le_antisymm hy' hy
  simpa using heq.deriv.deriv_eq

private lemma min_second_nonneg {f : ℝ → ℝ} {x : ℝ} (hm : IsLocalMin f x)
    (hf : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra! h
  exact h.ne (second_eq_zero_of_both_extrema hm
    (isLocalMax_of_deriv_deriv_neg h hm.deriv_eq_zero hf))

private lemma max_second_nonpos {f : ℝ → ℝ} {x : ℝ} (hM : IsLocalMax f x)
    (hf : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! h
  exact h.ne' (second_eq_zero_of_both_extrema
    (isLocalMin_of_deriv_deriv_pos h hM.deriv_eq_zero hf) hM)

/-- A continuous positive solution of a second-order ODE with an initial dip
and a single downward crossing of the potential attains its maximum on the
boundary. This is the comparison argument at the end of Section 4. -/
theorem ode_maximum_of_crossing {L M : ℝ} {a b c f : ℝ → ℝ}
    (hc : ∀ x z, 0 < x → x < z → z < L → c x ≤ 0 → c z < 0)
    (hcont : ContinuousOn f (Icc 0 L))
    (ha : ∀ t ∈ Ioo 0 L, 0 < a t) (hf : ∀ t ∈ Ioo 0 L, 0 < f t)
    (hode : ∀ t ∈ Ioo 0 L, a t * deriv (deriv f) t + b t * deriv f t + c t * f t = 0)
    (hleft : f 0 = M) (hright : f L ≤ M)
    (hdip : ∀ t ∈ Ioo 0 L, ∃ y ∈ Ioo 0 t, f y < M)
    {x : ℝ} (hx : x ∈ Icc 0 L) : f x ≤ M := by
  by_contra! hfx
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hcont
  have hfv : M < f v := hfx.trans_le (hmax hx)
  have hv' : v ∈ Ioo 0 L := by
    refine ⟨lt_of_le_of_ne hv.1 (fun he => ?_), lt_of_le_of_ne hv.2 (fun he => ?_)⟩
    · rw [← he, hleft] at hfv; exact lt_irrefl _ hfv
    · rw [he] at hfv; exact hfv.not_ge hright
  obtain ⟨y, hy, hfy⟩ := hdip v hv'
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y, ⟨hy.1.le, hy.2.le⟩⟩
    (hcont.mono (Icc_subset_Icc_right hv.2))
  have hfu : f u < M := (hmin ⟨hy.1.le, hy.2.le⟩).trans_lt hfy
  have hu' : u ∈ Ioo 0 v := by
    refine ⟨lt_of_le_of_ne hu.1 (fun he => ?_), lt_of_le_of_ne hu.2 (fun he => ?_)⟩
    · rw [← he, hleft] at hfu; exact lt_irrefl _ hfu
    · rw [he] at hfu; linarith
  have hu'' : u ∈ Ioo 0 L := ⟨hu'.1, hu'.2.trans hv'.2⟩
  have huc := (hcont u ⟨hu''.1.le, hu''.2.le⟩).continuousAt (Icc_mem_nhds hu''.1 hu''.2)
  have hvc := (hcont v hv).continuousAt (Icc_mem_nhds hv'.1 hv'.2)
  have hm := hmin.isLocalMin (Icc_mem_nhds hu'.1 hu'.2)
  have hM := hmax.isLocalMax (Icc_mem_nhds hv'.1 hv'.2)
  have huode := hode u hu''
  have hvode := hode v hv'
  rw [hm.deriv_eq_zero, mul_zero, add_zero] at huode
  rw [hM.deriv_eq_zero, mul_zero, add_zero] at hvode
  have hcu : c u ≤ 0 := by
    apply nonpos_of_mul_nonpos_left (b := f u) _ (hf u hu'')
    linarith [mul_nonneg (ha u hu'').le (min_second_nonneg hm huc)]
  have hcv := hc u v hu'.1 hu'.2 hv'.2 hcu
  have ht := mul_neg_of_neg_of_pos hcv (hf v hv')
  linarith [mul_nonpos_of_nonneg_of_nonpos (ha v hv').le (max_second_nonpos hM hvc)]

/-- Specialization to the exact coefficient and half-interval in Section 4. -/
theorem ode_maximum {p q : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hq : 0 < q) (hsub : 1/p + 1/q < 1) {a b f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 (1/2)))
    (ha : ∀ t ∈ Ioo 0 (1/2), 0 < a t) (hf : ∀ t ∈ Ioo 0 (1/2), 0 < f t)
    (hode : ∀ t ∈ Ioo 0 (1/2),
      a t * deriv (deriv f) t + b t * deriv f t + coeffC p q t * f t = 0)
    (hleft : f 0 = 1) (hright : f (1/2) = 1)
    (hdip : ∀ t ∈ Ioo 0 (1/2), ∃ y ∈ Ioo 0 t, f y < 1)
    {x : ℝ} (hx : x ∈ Icc 0 (1/2)) : f x ≤ 1 :=
  ode_maximum_of_crossing (fun _ _ => coeffC_neg_of_nonpos hp hp' hq hsub)
    hcont ha hf hode hleft hright.le hdip hx

end BinaryFourier.TwoPoint
