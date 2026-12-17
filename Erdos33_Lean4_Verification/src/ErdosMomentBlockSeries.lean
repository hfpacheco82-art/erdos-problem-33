import ErdosPhysicalMomentsKernel
import ErdosFixedOriginsMain
import Mathlib.Analysis.Normed.Group.Tannery

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def centeredMomentTerm (s : ℝ) (u : ℕ → ℝ) (k d : ℕ) : ℝ :=
  if d ≤ k then (SquareResidual.w s (k-d):ℝ)/s^k * Real.sqrt ((u k)^2-(s⁻¹)^(2*d)) else 0

theorem centered_moment_series_limit (s : ℝ) (hs : 4/3 ≤ s)
    (u : ℕ → ℝ) (x : ℝ) (Hu : Tendsto u atTop (𝓝 x))
    (hbound : ∀ᶠ k in atTop, u k ∈ Set.Icc 0 s) :
    Tendsto (fun k : ℕ => ∑ d ∈ range (k+1), centeredMomentTerm s u k d) atTop
      (𝓝 (2*SquareResidual.coef s*(∑' d, momentTerm s d x))) := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : 1 < s := by linarith
  let W := 2*SquareResidual.coef s+4
  have hW : 0 ≤ W := by dsimp [W]; linarith [SquareResidual.coef_pos s hs]
  have HE (k d : ℕ) (H : d≤k) : s^(k-d)/s^k=(s⁻¹)^d := by
    -- Replace only the exponent in the denominator to preserve k−d.
    have HW : s^k=s^(k-d)*s^d := by
      conv_lhs => rw [show k=k-d+d by omega]
      rw [pow_add]
    rw [HW,inv_pow]
    field_simp [hs₀.ne'] <;> ring
  have HWd (d : ℕ) : Tendsto (fun k : ℕ => k-d) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop (b+d)).mono (fun k hk => by omega)
  have HD (d : ℕ) : Tendsto (centeredMomentTerm s u · d) atTop
      (𝓝 (2*SquareResidual.coef s*momentTerm s d x)) := by
    have H := (original_width_asymptotic s hs).comp (HWd d)
    have H₀ := H.const_mul ((s⁻¹)^d)
    have H₁ : Tendsto (fun k => Real.sqrt ((u k)^2-(s⁻¹)^(2*d))) atTop
        (𝓝 (Real.sqrt (x^2-(s⁻¹)^(2*d)))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        ((Hu.pow 2).sub tendsto_const_nhds)
    convert (H₀.mul H₁).congr' (f₂:=(fun k => centeredMomentTerm s u k d)) ?_ using 1
    · unfold momentTerm
      ring
    · filter_upwards [eventually_ge_atTop d] with k hk
      simp only [centeredMomentTerm,if_pos hk,Function.comp_apply]
      rw [← HE k d hk]
      field_simp [hs₀.ne'] <;> ring
  have HS : Summable (fun d : ℕ => W*s*(s⁻¹)^d) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hs₀.le) ((inv_lt_one₀ hs₀).2 hs₁)).mul_left _
  have HEbound : ∀ᶠ k in atTop, ∀ d : ℕ, ‖centeredMomentTerm s u k d‖ ≤ W*s*(s⁻¹)^d := by
    filter_upwards [hbound] with k hk d
    unfold centeredMomentTerm
    split_ifs with h
    · have hq : 0 ≤ (s⁻¹)^d := by positivity
      have hR : 0 < s^k := pow_pos hs₀ _
      have HQ := (div_le_div_of_nonneg_right (owner_width_le_linear s hs (k-d)) hR.le)
      change (SquareResidual.w s (k-d):ℝ)/s^k ≤ (W*s^(k-d))/s^k at HQ
      rw [mul_div_assoc,HE k d h] at HQ
      have HX : 0 ≤ u k := by linarith only [hk.1]
      have HR := Real.sqrt_le_sqrt (show (u k)^2-(s⁻¹)^(2*d) ≤ (u k)^2 by exact sub_le_self _ (by positivity))
      rw [Real.sqrt_sq HX] at HR
      have HQ₀ : 0 ≤ (SquareResidual.w s (k-d):ℝ)/s^k := by positivity
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (mul_le_mul HQ (HR.trans hk.2) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [norm_zero]
      positivity
  have H := tendsto_tsum_of_dominated_convergence HS HD HEbound
  rw [tsum_mul_left] at H
  exact H.congr (fun k => by
    rw [tsum_eq_sum (s:=range (k+1))]
    intro d hd
    exact if_neg (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hd))

end ErdosT3
