import ErdosMomentBlockSeries

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def blockSqrtMoment (s : ℝ) (X j : ℕ) : ℝ :=
  ∑ a ∈ SquareResidual.block s j, Real.sqrt ((X:ℝ)-(a:ℝ))

noncomputable def blockCenterMoment (s : ℝ) (X j : ℕ) : ℝ :=
  (SquareResidual.w s j:ℝ)*Real.sqrt ((X:ℝ)-4*(s^j)^2)

theorem moment_offset_distance (s : ℝ) (hs : 4/3 ≤ s) (j a : ℕ)
    (ha : a ∈ SquareResidual.block s j) :
    |(a:ℝ)-4*(s^j)^2| ≤ (20+8*SquareResidual.coef s)*s^j := by
  obtain ⟨hl,hu⟩ := SquareResidual.block_bounds s j a ha
  have HL : (SquareResidual.lo s j:ℝ) ≤ a := by exact_mod_cast hl
  have HU : (a:ℝ) ≤ SquareResidual.hi s j := by exact_mod_cast hu
  have H := (abs_le.mp (SquareResidual.hi_error s hs j)).2
  have L := (abs_le.mp (SquareResidual.lo_error s j)).1
  have hr : 1 ≤ s^j := one_le_pow₀ (by linarith)
  apply abs_le.mpr
  constructor
  · have Hpos : 0 ≤ SquareResidual.coef s := (SquareResidual.coef_pos s hs).le
    nlinarith only [HL,L,hr,mul_nonneg Hpos (show 0 ≤ s^j by positivity)]
  · nlinarith only [HU,H,hr]

theorem block_moment_center_error (s : ℝ) (hs : 4/3 ≤ s) (j X : ℕ) :
    |blockSqrtMoment s X j-blockCenterMoment s X j| ≤
      (SquareResidual.w s j:ℝ)*Real.sqrt ((20+8*SquareResidual.coef s)*s^j) := by
  classical
  have HE : blockCenterMoment s X j =
      ∑ _ ∈ SquareResidual.block s j, Real.sqrt ((X:ℝ)-4*(s^j)^2) := by
    simp [blockCenterMoment,SquareResidual.block_card,nsmul_eq_mul]
  rw [HE,blockSqrtMoment,← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ SquareResidual.block s j,
      |Real.sqrt ((X:ℝ)-(a:ℝ))-Real.sqrt ((X:ℝ)-4*(s^j)^2)| :=
        Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ a ∈ SquareResidual.block s j, Real.sqrt ((20+8*SquareResidual.coef s)*s^j) := by
      apply Finset.sum_le_sum
      intro a ha
      apply (sqrt_weight_half_holder ..).trans
      apply Real.sqrt_le_sqrt
      have HE : (X:ℝ)-(a:ℝ)-((X:ℝ)-4*(s^j)^2) = -((a:ℝ)-4*(s^j)^2) := by ring
      rw [HE,abs_neg]
      exact moment_offset_distance s hs j a ha
    _ = _ := by simp [SquareResidual.block_card,nsmul_eq_mul]

theorem all_block_moments_error (s : ℝ) (hs : 4/3 ≤ s) (k X : ℕ) :
    |(∑ j ∈ range (k+2), blockSqrtMoment s X j)-
       (∑ j ∈ range (k+2), blockCenterMoment s X j)| ≤
      (SquareResidual.sumw s (k+1))*Real.sqrt ((20+8*SquareResidual.coef s)*s^(k+1)) := by
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  unfold SquareResidual.sumw
  rw [Finset.sum_mul,show k+1+1=k+2 by omega]
  apply Finset.sum_le_sum
  intro j hj
  apply (block_moment_center_error s hs j X).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by have := SquareResidual.coef_pos s hs; positivity)
  exact pow_le_pow_right₀ (by linarith : 1 ≤ s) (by have := Finset.mem_range.mp hj; omega)

theorem normalized_block_center_error_zero (s : ℝ) (hs : 4/3 ≤ s) (X : ℕ → ℕ) :
    Tendsto (fun k : ℕ =>
      ((∑ j ∈ range (k+2), blockSqrtMoment s (X k) j)-
       (∑ j ∈ range (k+2), blockCenterMoment s (X k) j))/(s^k)^2) atTop (𝓝 0) := by
  let C := (2*SquareResidual.coef s+4)*s/(s-1)
  let A := 20+8*SquareResidual.coef s
  have hC : 0 ≤ C := by
    dsimp [C]
    have := SquareResidual.coef_pos s hs
    have Hs : 0 < s-1 := by linarith
    have Hs₀ : 0 < s := by linarith
    positivity
  have hA : 0 ≤ A := by dsimp [A]; have := SquareResidual.coef_pos s hs; positivity
  have H := (Real.continuous_sqrt.continuousAt.tendsto.comp (SquareResidual.invscale s hs)).const_mul
    (C*s*Real.sqrt (A*s))
  simp only [Real.sqrt_zero,mul_zero] at H
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq,sub_zero]
  refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) H
  have hR : 0 < s^k := pow_pos (by linarith : 0 < s) _
  have HE := all_block_moments_error s hs k (X k)
  have Hc := sum_widths_coarse s hs (k+1)
  change SquareResidual.sumw s (k+1) ≤ C*s^(k+1) at Hc
  rw [abs_div,abs_of_pos (pow_pos hR _)]
  apply (div_le_iff₀ (pow_pos hR _)).2
  apply (HE.trans (mul_le_mul_of_nonneg_right Hc (Real.sqrt_nonneg _))).trans_eq
  change C*s^(k+1)*Real.sqrt (A*s^(k+1)) =
    C*s*Real.sqrt (A*s)*Real.sqrt (1/s^k)*(s^k)^2
  rw [pow_succ s k,show A*(s^k*s)=(A*s)*s^k by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_div (by positivity)]
  have hsqrt : 0 < Real.sqrt (s^k) := Real.sqrt_pos.mpr hR
  have Hsq := Real.sq_sqrt hR.le
  simp only [Real.sqrt_one]
  rw [show C*s*Real.sqrt (A*s)*(1/Real.sqrt (s^k))*(s^k)^2 =
       (C*s*Real.sqrt (A*s)*(s^k)^2)/Real.sqrt (s^k) by ring]
  apply (eq_div_iff hsqrt.ne').mpr
  nlinarith only [congrArg (fun x : ℝ => C*s*Real.sqrt (A*s)*s^k*x) Hsq]

end ErdosT3
