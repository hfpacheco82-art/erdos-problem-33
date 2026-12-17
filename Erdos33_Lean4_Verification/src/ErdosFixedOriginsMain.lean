import ErdosFixedOrigins

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem origin_sqrt_asymptotic (s : ℝ) (hs : 4/3 ≤ s) :
    Tendsto (fun k : ℕ => Real.sqrt (SquareResidual.b s k) / s^k) atTop (𝓝 1) := by
  have H := (tendsto_const_nhds (x:= (1:ℝ))).sub (SquareResidual.invscale s hs)
  rw [sub_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le H tendsto_const_nhds ?_ ?_
  · intro k
    have HR : 0 < s^k := pow_pos (by linarith : 0 < s) _
    have H₁ : 1 ≤ s^k := one_le_pow₀ (by linarith)
    have H₂ := SquareResidual.high_b s k
    have HB : (s^k-1)^2 ≤ SquareResidual.b s k := by nlinarith only [H₁,H₂]
    have HH := Real.sqrt_le_sqrt HB
    rw [Real.sqrt_sq (by linarith : 0 ≤ s^k-1)] at HH
    change 1-1/s^k ≤ Real.sqrt (SquareResidual.b s k) / s^k
    calc
      _ = (s^k-1)/s^k := by rw [sub_div,div_self HR.ne']
      _ ≤ _ := div_le_div_of_nonneg_right HH HR.le
  · intro k
    have HR : 0 < s^k := pow_pos (by linarith : 0 < s) _
    have H := Real.sqrt_le_sqrt (SquareResidual.low_b s k)
    rw [Real.sqrt_sq HR.le] at H
    exact (div_le_one₀ HR).2 H

theorem original_width_asymptotic (s : ℝ) (hs : 4/3 ≤ s) :
    Tendsto (fun k : ℕ => (SquareResidual.w s k:ℝ)/s^k) atTop (𝓝 (2*SquareResidual.coef s)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  have H := (SquareResidual.invscale s hs).const_mul 4
  simp only [mul_zero] at H
  refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) H
  have hR : 0 < s^k := pow_pos (by linarith : 0 < s) _
  have HE : (SquareResidual.w s k:ℝ)/s^k-2*SquareResidual.coef s =
      ((SquareResidual.w s k:ℝ)-2*SquareResidual.coef s*s^k)/s^k := by
    field_simp [hR.ne'] <;> ring
  rw [HE,abs_div,abs_of_pos hR,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right (SquareResidual.width_error s hs k) hR.le

/-- Fixed-origin partial rigidity under the original asymptotic upper
    bound, written as an explicit eventual envelope rather than invoking a
    potentially unbounded real-valued limsup. -/
theorem fixed_origins_rigidity_exact_scale (s : ℝ) (hs : 4/3 ≤ s)
    (w : ℕ → ℕ) (seed : Finset ℕ)
    (Hup : ∀ e : ℝ, 0 < e → ∀ᶠ k : ℕ in atTop,
      (w k:ℝ) ≤ (1+e)*(2*SquareResidual.coef s*Real.sqrt (SquareResidual.b s k)))
    (N : ℕ) (hcover : ∀ n ≥ N, ∃ d : ℕ, variableSet s w seed d ∧ ∃ u : ℕ, n=d+u^2) :
    Tendsto (fun k : ℕ => (w k:ℝ)/(2*SquareResidual.coef s*Real.sqrt (SquareResidual.b s k)))
      atTop (𝓝 1) := by
  have hc : 0 < SquareResidual.coef s := SquareResidual.coef_pos s hs
  have hs₀ : 0 < s := by linarith
  have Hplus : Tendsto (fun k : ℕ => ((w k-SquareResidual.w s k:ℕ):ℝ)/s^k) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let e := δ/(8*SquareResidual.coef s)
    have he : 0 < e := by dsimp [e]; positivity
    have HT := (SquareResidual.invscale s hs).const_mul 4
    simp only [mul_zero] at HT
    have HE : 2*SquareResidual.coef s*e = δ/4 := by
      dsimp [e]
      field_simp [hc.ne'] <;> ring
    filter_upwards [Hup e he,(tendsto_order.mp HT).2 (δ/2) (by positivity)] with k hK hr
    have hR := pow_pos hs₀ k
    have HH := Real.sqrt_le_sqrt (SquareResidual.low_b s k)
    rw [Real.sqrt_sq hR.le] at HH
    have H₀ := mul_le_mul_of_nonneg_left HH (show 0 ≤ (1+e)*(2*SquareResidual.coef s) by positivity)
    have HW := (abs_le.mp (SquareResidual.width_error s hs k)).1
    have Hu : (w k:ℝ)-(SquareResidual.w s k:ℝ) ≤ δ/4*s^k+4 := by
      linarith only [hK,H₀,HW,congrArg (fun x : ℝ => x*s^k) HE]
    have HC : ((w k-SquareResidual.w s k:ℕ):ℝ) ≤ δ/4*s^k+4 := by
      by_cases h : SquareResidual.w s k ≤ w k
      · rwa [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),Nat.cast_zero]
        positivity
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by positivity) hR.le)]
    have HR := div_le_div_of_nonneg_right HC hR.le
    rw [add_div,mul_div_cancel_right₀ _ hR.ne',div_eq_mul_one_div 4] at HR
    linarith only [HR,hr,hδ]
  have Hwidth := (fixed_origins_width_rigidity s hs w seed Hplus N hcover).add
    (original_width_asymptotic s hs)
  have Hwidth' : Tendsto (fun k : ℕ => (w k:ℝ)/s^k) atTop (𝓝 (2*SquareResidual.coef s)) := by
    simp only [zero_add] at Hwidth
    exact Hwidth.congr (fun k => by rw [← add_div]; congr 1; ring)
  have Hbase := (origin_sqrt_asymptotic s hs).const_mul (2*SquareResidual.coef s)
  rw [mul_one] at Hbase
  have HF := Hwidth'.div Hbase (by positivity)
  rw [div_self (by positivity : 2*SquareResidual.coef s ≠ 0)] at HF
  refine HF.congr (fun k => ?_)
  change ((w k:ℝ)/s^k)/(2*SquareResidual.coef s*(Real.sqrt (SquareResidual.b s k)/s^k)) = _
  have HR : s^k ≠ 0 := pow_ne_zero _ hs₀.ne'
  rw [← mul_div_assoc,div_div_div_cancel_right₀ HR]

end ErdosT3
