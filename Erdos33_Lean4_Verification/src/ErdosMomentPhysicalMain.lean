import ErdosMomentUnion

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def momentCut (s : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℕ :=
  ⌊4*(u k)^2*(s^k)^2⌋₊

noncomputable def cutPhase (s : ℝ) (X : ℕ) (k : ℕ) : ℝ :=
  Real.sqrt ((X:ℝ)/(4*(s^k)^2))

theorem moment_cut_phase_limit (s : ℝ) (hs : 4/3 ≤ s) (u : ℕ → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (Hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k : ℕ => cutPhase s (momentCut s u k) k) atTop (𝓝 x) := by
  have H := ((SquareResidual.invscale s hs).pow 2).const_mul (1/4:ℝ)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at H
  have L : Tendsto (fun k : ℕ => (momentCut s u k:ℝ)/(4*(s^k)^2)-(u k)^2)
      atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) H
    have HR : 0 < s^k := pow_pos (by linarith : 0 < s) _
    have H₀ : (momentCut s u k:ℝ) ≤ 4*(u k)^2*(s^k)^2 := Nat.floor_le (by positivity)
    have H₁ : 4*(u k)^2*(s^k)^2 < (momentCut s u k:ℝ)+1 := Nat.lt_floor_add_one _
    have HE : (momentCut s u k:ℝ)/(4*(s^k)^2)-(u k)^2 =
      ((momentCut s u k:ℝ)-4*(u k)^2*(s^k)^2)/(4*(s^k)^2) := by
      field_simp [HR.ne'] <;> ring
    rw [HE,abs_div,abs_of_pos (show (0:ℝ) < 4*(s^k)^2 by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < 4*(s^k)^2)).2
    have H₂ : |(momentCut s u k:ℝ)-4*(u k)^2*(s^k)^2| ≤ 1 :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    convert H₂ using 1
    field_simp [HR.ne'] <;> ring
  have LL := L.add (Hu.pow 2)
  simp only [zero_add,sub_add_cancel] at LL
  exact (by
    simpa only [Real.sqrt_sq hx] using Real.continuous_sqrt.continuousAt.tendsto.comp LL :
      Tendsto (fun k => cutPhase s (momentCut s u k) k) atTop (𝓝 x))

theorem moment_cut_growth (s : ℝ) (hs : 4/3 ≤ s) (u : ℕ → ℝ)
    (Hu : ∀ᶠ k in atTop, u k ∈ Set.Icc 1 s) :
    Tendsto (momentCut s u) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hs₁ : 1 < s := by linarith
  filter_upwards [Hu,tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hs₁) ((b:ℝ)+1)] with k h hk
  apply Nat.le_floor
  have H₀ : 1 ≤ (u k)^2 := by nlinarith only [h.1,sq_nonneg (u k-1)]
  have H₁ : (s^k)^2 ≤ (u k)^2*(s^k)^2 := by nlinarith only [mul_le_mul_of_nonneg_right H₀ (sq_nonneg (s^k))]
  have H₂ : 0 ≤ s^k*(s^k-1) := mul_nonneg (by positivity) (by linarith)
  nlinarith only [H₁,H₂,hk,Nat.cast_nonneg (α:=ℝ) b]

theorem cut_stays_before_future (s : ℝ) (hs : 4/3 ≤ s) (u : ℕ → ℝ)
    (Hu : ∀ᶠ k in atTop, u k ∈ Set.Icc 1 s) :
    ∀ᶠ k in atTop, momentCut s u k < SquareResidual.lo s (k+2) := by
  have hs₁ : 1 < s := by linarith
  let d := s^4-s^2
  have hd : 0 < d := by
    dsimp [d]
    nlinarith only [mul_pos (show 0 < s^2 by positivity)
      (show 0 < s^2-1 by nlinarith [mul_pos (show 0 < s-1 by linarith) (show 0 < s+1 by linarith)])]
  filter_upwards [Hu,tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hs₁) (max 1 (2/d))] with k h hk
  have hk₁ : 1 ≤ s^k := (le_max_left ..).trans hk
  have hk₂ : 2 ≤ s^k*d := (div_le_iff₀ hd).mp ((le_max_right ..).trans hk)
  have BP := mul_le_mul_of_nonneg_right hk₂ (show 0 ≤ s^k by positivity)
  have HU : (momentCut s u k:ℝ) ≤ 4*s^2*(s^k)^2 := by
    exact (Nat.floor_le (by positivity)).trans (by
      have hh := pow_le_pow_left₀ (show 0 ≤ u k by linarith only [h.1]) h.2 2
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (s^k))])
  have HL := (abs_le.mp (SquareResidual.lo_error s (k+2))).1
  rw [show (s^(k+2))^2 = (s^k)^2*s^4 by rw [pow_add]; ring] at HL
  dsimp [d] at BP
  exact_mod_cast (show (momentCut s u k:ℝ) < SquareResidual.lo s (k+2) by
    nlinarith only [BP,hk₁,HU,HL])

theorem centered_moment_at_cut (s : ℝ) (hs : 4/3 ≤ s) (u : ℕ → ℝ) :
    ∀ k : ℕ, u k ∈ Set.Icc 1 s →
      (∑ j ∈ range (k+2), blockCenterMoment s (momentCut s u k) j)/(s^k)^2 =
      2*∑ d ∈ range (k+1), centeredMomentTerm s
        (fun j => cutPhase s (momentCut s u j) j) k d := by
  intro k hk
  have hR : 0 < s^k := pow_pos (by linarith : 0 < s) _
  have h₀ : 0 < s := by linarith
  let X := momentCut s u k
  have HX : (X:ℝ) ≤ 4*s^2*(s^k)^2 := by
    have HU := pow_le_pow_left₀ (show 0 ≤ u k by linarith only [hk.1]) hk.2 2
    exact (Nat.floor_le (by positivity)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right HU (sq_nonneg (s^k))])
  have Hfuture : blockCenterMoment s X (k+1)=0 := by
    unfold blockCenterMoment
    rw [pow_succ s k,Real.sqrt_eq_zero_of_nonpos (by nlinarith only [HX]),mul_zero]
  change (∑ j ∈ range (k+2), blockCenterMoment s X j)/(s^k)^2 = _
  rw [Finset.sum_range_succ,Hfuture,add_zero,← Finset.sum_range_reflect _ (k+1),Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hD : d≤k := by have := Finset.mem_range.mp hd; omega
  rw [show k+1-1-d=k-d by omega]
  unfold blockCenterMoment centeredMomentTerm
  rw [if_pos hD]
  dsimp only
  change _ = 2*((SquareResidual.w s (k-d):ℝ)/s^k*Real.sqrt ((cutPhase s X k)^2-(s⁻¹)^(2*d)))
  have HP : s^k=s^(k-d)*s^d := by
    conv_lhs => rw [show k=k-d+d by omega]
    rw [pow_add]
  have HE : (s^(k-d))^2=(s^k)^2*(s⁻¹)^(2*d) := by
    rw [HP,mul_pow,inv_pow,pow_mul]
    field_simp [h₀.ne']
    simp only [← pow_mul,Nat.mul_comm]
  have HF : (X:ℝ)-4*(s^(k-d))^2 =
      (2*s^k)^2*((cutPhase s X k)^2-(s⁻¹)^(2*d)) := by
    unfold cutPhase
    rw [Real.sq_sqrt (by positivity),HE]
    field_simp [hR.ne'] <;> ring
  rw [HF,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  field_simp [hR.ne'] <;> ring

end ErdosT3
