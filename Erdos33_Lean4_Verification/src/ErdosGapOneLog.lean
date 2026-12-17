import ErdosLogBounds

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

theorem logLoss_cube_lower (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z<1) :
    (128:ℝ)/27*z^4 ≤ logLoss z^3 := by
  have H := logLoss_jensen_bound z hz₀ hz₁
  have hd : 0 < 2-z := by linarith
  have hj : 0 ≤ 2*z/(2-z) := div_nonneg (by positivity) hd.le
  apply le_trans _ (pow_le_pow_left₀ hj H 3)
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hd 3)).2
  have HP : 16*z*(2-z)^3 ≤ 27 := by
    have H := mul_nonneg (sq_nonneg (2*z-1)) (show 0 ≤ 4*z^2-20*z+27 by
      nlinarith only [sq_nonneg z,hz₁])
    nlinarith only [H]
  have HP' := mul_le_mul_of_nonneg_right HP (show 0 ≤ z^3 by positivity)
  nlinarith only [HP']

theorem rational_cubic_gain (v : ℝ) (hv : 0 ≤ v) :
    300*v ≤ 159*(1+v^3) := by
  by_cases h : v ≤ 53/100
  · have H : 0 ≤ v^3 := by positivity
    linarith only [h,H]
  · let r : ℝ := 127/160
    have H := mul_nonneg (sq_nonneg (v-r)) (show 0 ≤ v+2*r by dsimp [r]; positivity)
    dsimp [r] at H
    nlinarith only [H,h]

theorem log_cubic_rational_bound (v : ℝ) (hv : 0 ≤ v) :
    Real.log (1+v^3) ≤ (159/200:ℝ)*v^2 := by
  let f := fun y : ℝ => (159/200:ℝ)*y^2-Real.log (1+y^3)
  have D (y : ℝ) (hy : y ∈ Icc 0 v) :
      HasDerivAt f ((159/100:ℝ)*y-3*y^2/(1+y^3)) y := by
    have HP : 0 < 1+y^3 := by have := hy.1; positivity
    have H₀ := ((hasDerivAt_id y).pow 2).const_mul (159/200:ℝ)
    have H₁ := ((hasDerivAt_const y (1:ℝ)).add ((hasDerivAt_id y).pow 3)).log HP.ne'
    convert H₀.sub H₁ using 1
    dsimp
    ring
  have Hm : MonotoneOn f (Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
      (fun y hy => (D y hy).continuousAt.continuousWithinAt)
      (fun y hy => (D y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have h := interior_subset hy
    rw [(D y h).deriv, sub_nonneg]
    apply (div_le_iff₀ (show 0 < 1+y^3 by have := h.1; positivity)).2
    have HE := mul_le_mul_of_nonneg_right (rational_cubic_gain y h.1) h.1
    nlinarith only [HE]
  have H := Hm (show (0:ℝ) ∈ Set.Icc 0 v from ⟨le_rfl,hv⟩)
    (show v ∈ Set.Icc 0 v from ⟨hv,le_rfl⟩) hv
  simpa [f,sub_nonneg] using H

/-- The gap-one obstruction, with the combinatorial constraint in its
    polynomial form. Rational bounds suffice; no numerical test of a
    continuum of parameters is involved. -/
theorem gap_one_log_strict (C q α y β : ℝ)
    (hC : 0 < C) (hCu : C < 147/25) (hq : 1 < q) (hα : 0 < α)
    (hy : 0 ≤ y) (hβ : 0 < β) (hby : β^3 ≤ y^4)
    (hD : q^2=1+(C*α)^2) (hz : 2*α*y < 1) :
    β*Real.log q < logLoss (2*α*y) := by
  let z := 2*α*y
  let r := (C*α)^((2:ℝ)/3)
  have hr : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have HE : r^3=(C*α)^2 := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (show 0 ≤ C*α by positivity)]
    norm_num
  have HH := log_cubic_rational_bound r hr
  rw [HE,← hD,Real.log_pow] at HH
  have Hq : Real.log q ≤ (159/400:ℝ)*r^2 := by norm_num at HH; linarith only [HH]
  have hqp : 0 < Real.log q := Real.log_pos hq
  have HL := logLoss_cube_lower z (by dsimp [z]; positivity) hz
  have H₁ : (β*Real.log q)^3 ≤ ((159/400:ℝ)^3)*(C*α)^4*β^3 := by
    have H := pow_le_pow_left₀ hqp.le Hq 3
    have HH : (r^2)^3=(C*α)^4 := by rw [show (r^2)^3=(r^3)^2 by ring,HE]; ring
    rw [mul_pow,HH] at H
    rw [mul_pow,mul_comm (β^3)]
    exact mul_le_mul_of_nonneg_right H (by positivity)
  have H₂ : (β*Real.log q)^3 < (2048:ℝ)/27*α^4*β^3 := by
    apply H₁.trans_lt
    rw [mul_pow]
    have H := pow_lt_pow_left₀ hCu hC.le (by decide : (4:ℕ) ≠ 0)
    have HH : (159/400:ℝ)^3*C^4 < (2048:ℝ)/27 := by
      nlinarith only [H]
    have HH' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right HH (pow_pos hα 4)) (pow_pos hβ 3)
    convert HH' using 1 <;> ring
  have H₃ : (2048:ℝ)/27*α^4*β^3 ≤ (128:ℝ)/27*z^4 := by
    have H := mul_le_mul_of_nonneg_left hby (show 0 ≤ (2048:ℝ)/27*α^4 by positivity)
    unfold z
    convert H using 1 <;> ring
  apply lt_of_not_ge
  intro h
  have hL : 0 ≤ logLoss z := (show 0 ≤ z by dsimp [z]; positivity).trans
    (logLoss_ge_self z (by dsimp [z]; positivity) hz)
  have hpow := pow_le_pow_left₀ hL h 3
  exact (not_lt_of_ge hpow) (H₂.trans_le (H₃.trans HL))

end ErdosT3
