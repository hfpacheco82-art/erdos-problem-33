import ErdosGapTwoLog

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

theorem logLoss_scale_strict (μ z : ℝ) (hμ : 1<μ) (hz : 0 < z)
    (h : μ*z<1) : μ*logLoss z < logLoss (μ*z) := by
  have hL : 0 < μ := by linarith
  have hi : 0 < μ⁻¹ := inv_pos.mpr hL
  have hi' : 0 < 1-μ⁻¹ := sub_pos.mpr ((inv_lt_one₀ hL).2 hμ)
  have H := logLoss_strict_convex.2 (show μ*z ∈ Set.Iio (1:ℝ) from h)
    (show (0:ℝ) ∈ Set.Iio 1 by norm_num) (ne_of_gt (mul_pos hL hz)) hi hi'
    (show μ⁻¹+(1-μ⁻¹)=1 by ring)
  simp only [smul_eq_mul,logLoss_zero,mul_zero,add_zero] at H
  rw [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul] at H
  have HH := mul_lt_mul_of_pos_left H hL
  rwa [← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul] at HH

theorem gap_two_small_comparison (α y β : ℝ) (hα : 0<α) (hu : α≤ 1/2)
    (hy : 0 < y) (hβ : β≤ y) (hβ' : β≤ y/2+y^2) (hz : 2*α*y<1) :
    2*β*logLoss α ≤ logLoss (2*α*y) ∧
      (y≠1/2 → 2*β*logLoss α < logLoss (2*α*y)) := by
  have hF : 0 ≤ logLoss α := hα.le.trans (logLoss_ge_self α hα.le (by linarith))
  rcases lt_trichotomy y (1/2) with h|h|h
  · have H := gap_two_scaled_log_strict α (2*y) hα hu (by positivity) (by linarith)
    have HF : 2*β*logLoss α < logLoss (2*α*y) := by
      have HB := mul_le_mul_of_nonneg_right hβ' hF
      rw [show α*(2*y)=2*α*y by ring] at H
      nlinarith only [H,HB]
    exact ⟨HF.le,fun _ => HF⟩
  · refine ⟨?_,fun H => False.elim (H h)⟩
    rw [h] at hβ ⊢
    rw [show 2*α*(1/2)=α by ring]
    nlinarith only [mul_le_mul_of_nonneg_right hβ hF]
  · have H := logLoss_scale_strict (2*y) α (by linarith) hα (by nlinarith only [hz])
    have HF : 2*β*logLoss α < logLoss (2*α*y) := by
      have HB := mul_le_mul_of_nonneg_right hβ hF
      rw [show 2*y*α=2*α*y by ring] at H
      nlinarith only [H,HB]
    exact ⟨HF.le, fun _ => HF⟩

theorem logLoss_half : logLoss (1/2) = Real.log 2 := by
  unfold logLoss
  rw [show 1-(1:ℝ)/2=(2:ℝ)⁻¹ by norm_num,Real.log_inv,neg_neg]

theorem log_q_large_load (C q α : ℝ) (hC : 0 < C) (hCu : C<6) (hq : 1 < q)
    (hα : 1/2<α) (hD : q^2=1+(C*α)^2) :
    Real.log q < 4*α*Real.log 2 := by
  have hq₀ : 0 < q := by linarith
  have hα₀ : 0<α := by linarith
  have H₀ : C^2<36 := by
    have H := pow_lt_pow_left₀ hCu hC.le (by decide : (2:ℕ)≠0)
    norm_num at H
    exact H
  have H₁ : 1 ≤ 4*α^2 := by nlinarith only [mul_nonneg (show 0≤ 2*α-1 by linarith) (show 0≤ 2*α+1 by linarith)]
  have HP : q<4*(2*α) := by
    have H : q^2<(4*(2*α))^2 := by
      have H := mul_lt_mul_of_pos_right H₀ (sq_pos_of_pos hα₀)
      nlinarith only [H,hD,H₁,mul_pos (show 0<α by linarith) (show 0<α by linarith)]
    exact lt_of_not_ge (fun h => (not_lt_of_ge (pow_le_pow_left₀ (by positivity) h 2)) H)
  have Hlog := Real.log_lt_log hq₀ HP
  rw [Real.log_mul (by norm_num) (by positivity),
    show (4:ℝ)=2^2 by norm_num,Real.log_pow] at Hlog
  norm_num at Hlog
  have Hlog2 : 2/3 ≤ Real.log 2 := by
    have HH := logLoss_jensen_bound (1/2) (by norm_num) (by norm_num)
    rw [logLoss_half] at HH
    norm_num at HH
    exact HH
  have Hx := Real.log_le_sub_one_of_pos (show 0<2*α by positivity)
  have Hmul := mul_le_mul_of_nonneg_left (show 1 ≤ 2*Real.log 2 by linarith only [Hlog2])
    (show 0 ≤ 2*α-1 by linarith)
  nlinarith only [Hlog,Hx,Hmul]

theorem gap_two_large_log_strict (C q α y β : ℝ) (hC : 0 < C) (hCu : C<6)
    (hq : 1 < q) (hα : 1/2<α) (hD : q^2=1+(C*α)^2)
    (hy : 0 < y) (hβ₀ : 0<β) (hβ : β≤ y) (hβ' : β≤ y/2+y^2) (hz : 2*α*y<1) :
    β*Real.log q < logLoss (2*α*y) := by
  have hy₁ : y < 1 := by
    nlinarith only [mul_lt_mul_of_pos_right (show 1 < 2*α by linarith) hy,hz]
  have H := (gap_two_small_comparison (1/2) y β (by norm_num) (by norm_num) hy hβ hβ'
    (by simpa using hy₁)).1
  norm_num [logLoss_half] at H
  have HF := logLoss_scale_strict (2*α) y (by linarith) hy hz
  have HE := mul_le_mul_of_nonneg_left H (show 0≤ 2*α by linarith)
  have HD := mul_lt_mul_of_pos_left (log_q_large_load C q α hC hCu hq hα hD) hβ₀
  nlinarith only [HD,HF,HE]

theorem gap_three_or_more_log_strict (C q α y β : ℝ)
    (hC : 0 < C) (hCu : C<6) (hq : 1 < q) (hα : 0<α) (hD : q^2=1+(C*α)^2)
    (hy : 0≤ y) (hβ₀ : 0<β) (hβ : β≤ 3*y/4) (hz : 2*α*y<1) :
    β*Real.log q < logLoss (2*α*y) := by
  have H := log_root_gain q hq
  have HE : Real.sqrt (q^2-1)=C*α := by
    rw [hD,add_sub_cancel_left,Real.sqrt_sq (by positivity)]
  rw [HE] at H
  have HH := mul_lt_mul_of_pos_right hCu hα
  have HL : Real.log q < (8/3:ℝ)*α := by linarith only [H,HH]
  have Hβ := mul_lt_mul_of_pos_left HL hβ₀
  have Hβ' := mul_le_mul_of_nonneg_right hβ (show 0 ≤ (8/3:ℝ)*α by positivity)
  exact (show β*Real.log q < 2*α*y by nlinarith only [Hβ,Hβ']).trans_le
    (logLoss_ge_self _ (by positivity) hz)

end ErdosT3
