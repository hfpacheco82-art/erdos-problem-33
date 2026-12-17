import ErdosLogBounds

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

theorem inv_strict_jensen (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y) (hne : x≠y)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    1/(a*x+b*y) < a*(1/x)+b*(1/y) := by
  have hm : 0 < a*x+b*y := by positivity
  have hxy : 0 < x*y*(a*x+b*y) := by positivity
  have H : a*(1/x)+b*(1/y)-1/(a*x+b*y) =
      a*b*(x-y)^2/(x*y*(a*x+b*y)) := by
    field_simp [hx.ne',hy.ne',hm.ne']
    have E : b=1-a := by linarith
    rw [E]
    ring
  have Hpos : 0 < a*b*(x-y)^2/(x*y*(a*x+b*y)) :=
    div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hxy
  linarith only [H,Hpos]

/-- A strictly convex derivative whose right endpoint is nonpositive
    forces a strictly positive bump if the function vanishes at both ends.
    Two mean-value points suffice. -/
theorem strict_bump_from_slope (f g : ℝ → ℝ)
    (D : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (C : StrictConvexOn ℝ (Icc (0:ℝ) 1) g)
    (h₀ : f 0=0) (h₁ : f 1=0) (hG : g 1≤ 0) (z : ℝ) (hz₀ : 0 < z) (hz₁ : z<1) :
    0 < f z := by
  apply lt_of_not_ge
  intro hf
  have HD₀ : ContinuousOn f (Icc 0 z) := fun x hx =>
    (D x ⟨hx.1,hx.2.trans hz₁.le⟩).continuousAt.continuousWithinAt
  have HD₁ : ContinuousOn f (Icc z 1) := fun x hx =>
    (D x ⟨hz₀.le.trans hx.1,hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope f g hz₀ HD₀
    (fun x hx => D x ⟨hx.1.le,hx.2.le.trans hz₁.le⟩)
  obtain ⟨w,hw,hw'⟩ := exists_hasDerivAt_eq_slope f g hz₁ HD₁
    (fun x hx => D x ⟨hz₀.le.trans hx.1.le,hx.2.le⟩)
  have hv₀ : g v ≤ 0 := by
    rw [hv',h₀,sub_zero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hf hz₀.le
  have hw₀ : 0 ≤ g w := by
    rw [hw',h₁,zero_sub]
    exact div_nonneg (neg_nonneg.mpr hf) (sub_nonneg.mpr hz₁.le)
  have hV : v < 1 := hv.2.trans hz₁
  have hvw : v < w := hv.2.trans hw.1
  let b := (w-v)/(1-v)
  let a := 1-b
  have hb : 0 < b := div_pos (sub_pos.mpr hvw) (sub_pos.mpr hV)
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (sub_pos.mpr hV)).mpr (by linarith [hw.2]))
  have hab : a+b=1 := by dsimp [a]; ring
  have HW : a*v+b*1=w := by dsimp [a,b]; field_simp [show 1-v ≠ 0 by linarith]; ring
  have HH := C.2 (show v ∈ Set.Icc (0:ℝ) 1 from ⟨hv.1.le,hV.le⟩)
    (show (1:ℝ) ∈ Set.Icc 0 1 by simp) hV.ne ha hb hab
  simp only [smul_eq_mul] at HH
  rw [HW] at HH
  exact (not_lt_of_ge hw₀) (HH.trans_le (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos ha.le hv₀) (mul_nonpos_of_nonneg_of_nonpos hb.le hG)))

noncomputable def gapBump (α z : ℝ) : ℝ :=
  logLoss (α*z) - z*(1+z)*logLoss α/2

noncomputable def gapSlope (α z : ℝ) : ℝ :=
  α/(1-α*z) - (1+2*z)*logLoss α/2

theorem deriv_gap_bump (α z : ℝ) (h : α*z<1) :
    HasDerivAt (gapBump α) (gapSlope α z) z := by
  have Hlin := (hasDerivAt_id z).const_mul α
  have H₀ := (hasDerivAt_logLoss (α*z) h).comp z Hlin
  have HP := (hasDerivAt_id z).mul ((hasDerivAt_const z (1:ℝ)).add (hasDerivAt_id z))
  have H₁ := (HP.mul_const (logLoss α)).div_const 2
  convert H₀.sub H₁ using 1
  unfold gapSlope
  dsimp
  ring

theorem gap_slope_strict_convex (α : ℝ) (hα : 0<α) (hu : α≤ 1/2) :
    StrictConvexOn ℝ (Icc (0:ℝ) 1) (gapSlope α) := by
  refine ⟨convex_Icc 0 1,?_⟩
  intro x hx y hy hne a b ha hb hab
  have hX : 0<1-α*x := by nlinarith only [mul_le_mul_of_nonneg_left hx.2 hα.le,hu]
  have hY : 0<1-α*y := by nlinarith only [mul_le_mul_of_nonneg_left hy.2 hα.le,hu]
  have hXY : 1-α*x ≠ 1-α*y := by
    intro he
    have H := (mul_left_cancel₀ hα.ne' (show α*x=α*y by linarith))
    exact hne H
  have H := mul_lt_mul_of_pos_left (inv_strict_jensen _ _ a b hX hY hXY ha hb hab) hα
  have E : 1-α*(a*x+b*y)=a*(1-α*x)+b*(1-α*y) := by
    nlinarith only [hab]
  have EA : (1+2*(a*x+b*y))*logLoss α/2 =
      a*((1+2*x)*logLoss α/2)+b*((1+2*y)*logLoss α/2) := by
    rw [show b=1-a by linarith]
    ring
  simp only [smul_eq_mul,gapSlope,div_eq_mul_inv,one_mul] at H ⊢
  rw [E]
  simp only [div_eq_mul_inv] at EA
  rw [EA]
  nlinarith only [H]

/-- Strict E04.5 small-load inequality. This version does not use a
    power-series differentiation argument for the quotient of logarithms. -/
theorem gap_two_scaled_log_strict (α z : ℝ) (hα : 0<α) (hu : α≤ 1/2)
    (hz₀ : 0 < z) (hz₁ : z<1) :
    z*(1+z)*logLoss α/2 < logLoss (α*z) := by
  have H : 0 < gapBump α z := by
    apply strict_bump_from_slope (gapBump α) (gapSlope α) _
      (gap_slope_strict_convex α hα hu) _ _ _ z hz₀ hz₁
    · intro t ht
      exact deriv_gap_bump α t (by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hα.le,hu])
    · simp [gapBump,logLoss_zero]
    · simp [gapBump]; ring
    · have hJ := logLoss_jensen_bound α hα.le (by linarith)
      have H : α/(1-α) ≤ 3*α/(2-α) := by
        apply (div_le_div_iff₀ (by linarith : 0<1-α) (by linarith : 0<2-α)).2
        nlinarith only [mul_nonneg hα.le (show 0≤ 1-2*α by linarith)]
      unfold gapSlope
      simp only [mul_one]
      rw [show (1:ℝ)+2=3 by norm_num]
      have h := mul_le_mul_of_nonneg_left hJ (by norm_num : (0:ℝ)≤ 3/2)
      rw [show (3:ℝ)/2*(2*α/(2-α))=3*α/(2-α) by ring] at h
      linarith only [H,h]
  exact sub_pos.mp H

end ErdosT3
