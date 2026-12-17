import ErdosMomentPhysicalMain

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem normalized_union_error_zero (s : ℝ) (hs : 4/3 ≤ s) (u : ℕ → ℝ)
    (Hu : ∀ᶠ k in atTop, u k ∈ Set.Icc 1 s) :
    Tendsto (fun k : ℕ => (residualMoment s (momentCut s u k)-
      (∑ j ∈ range (k+2), blockSqrtMoment s (momentCut s u k) j))/(s^k)^2) atTop (𝓝 0) := by
  obtain ⟨K,HK⟩ := eventually_atTop.mp (SquareResidual.separated s hs)
  let C := SquareResidual.constant s+3+SquareResidual.sumw s K
  have H := (SquareResidual.invscale s hs).const_mul (2*s*C)
  simp only [mul_zero] at H
  have Hb : ∀ᶠ k in atTop, |(residualMoment s (momentCut s u k)-
      (∑ j ∈ range (k+2), blockSqrtMoment s (momentCut s u k) j))/(s^k)^2| ≤
      (2*s*C)*(1/s^k) := by
    filter_upwards [Hu,cut_stays_before_future s hs u Hu,eventually_ge_atTop K,
      (moment_cut_growth s hs u Hu).eventually (SquareResidual.upper_eventually s hs 1 zero_lt_one),
      (moment_cut_growth s hs u Hu).eventually (eventually_ge_atTop 1)] with k h hF hK hUp hPos
    let X := momentCut s u k
    have HR : 0 < s^k := pow_pos (by linarith : 0 < s) _
    have Hp : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < X by omega))
    have HB := moment_union_ledger_error s K k X (by omega) HK hF
    have HN : SquareResidual.count s X ≤ (SquareResidual.constant s+1)*Real.sqrt X :=
      (div_le_iff₀ Hp).mp hUp
    have HH : Real.sqrt X ≤ 2*s*s^k := by
      have HU := pow_le_pow_left₀ (show 0 ≤ u k by linarith only [h.1]) h.2 2
      have H' : (X:ℝ) ≤ (2*s*s^k)^2 := (Nat.floor_le (by positivity)).trans (by
        nlinarith only [mul_le_mul_of_nonneg_right HU (sq_nonneg (s^k))])
      exact (Real.sqrt_le_sqrt H').trans_eq (Real.sqrt_sq (by positivity))
    have HC : 0 ≤ C := by
      have Hc : 0 ≤ SquareResidual.constant s := by
        unfold SquareResidual.constant
        exact div_nonneg (mul_nonneg (by linarith) (SquareResidual.coef_pos s hs).le) (by linarith)
      have HW : 0 ≤ SquareResidual.sumw s K := by unfold SquareResidual.sumw; positivity
      dsimp [C]; linarith
    have Htot := HB.trans (show SquareResidual.count s X+(2+SquareResidual.sumw s K)*Real.sqrt X ≤ C*Real.sqrt X by
      dsimp [C]; linarith only [HN])
    change |(residualMoment s X-∑ j ∈ range (k+2), blockSqrtMoment s X j)/(s^k)^2| ≤ _
    rw [abs_div,abs_of_pos (pow_pos HR _)]
    apply (div_le_iff₀ (pow_pos HR _)).2
    exact (Htot.trans (mul_le_mul_of_nonneg_left HH HC)).trans_eq (by field_simp [HR.ne']; ring)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq,sub_zero] using squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) Hb H

set_option maxHeartbeats 1500000 in
/-- At every limit phase in the closed interval, the physical first
    moment of the original set converges to the exact infinite profile. -/
theorem residual_first_moment_profile (s : ℝ) (hs : 4/3 ≤ s)
    (u : ℕ → ℝ) (x : ℝ) (hx : x ∈ Set.Icc 1 s)
    (Hu : Tendsto u atTop (𝓝 x)) (hU : ∀ᶠ k in atTop, u k ∈ Set.Icc 1 s) :
    Tendsto (fun k : ℕ => residualMoment s (momentCut s u k)/(momentCut s u k:ℝ))
      atTop (𝓝 (momentProfile s x)) := by
  have hxs : 0 < x := by linarith only [hx.1]
  let X := momentCut s u
  let v := fun j => cutPhase s (X j) j
  have HV : Tendsto v atTop (𝓝 x) := moment_cut_phase_limit s hs u x hxs.le Hu
  have HVb : ∀ᶠ k in atTop, v k ∈ Set.Icc 0 s := by
    filter_upwards [hU] with k hk
    have HR : 0 < s^k := pow_pos (by linarith : 0 < s) _
    refine ⟨Real.sqrt_nonneg _,?_⟩
    unfold v cutPhase
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith, (div_le_iff₀ (show 0 < 4*(s^k)^2 by positivity)).2 ?_⟩
    have HH := pow_le_pow_left₀ (show 0 ≤ u k by linarith only [hk.1]) hk.2 2
    change (momentCut s u k:ℝ) ≤ _
    exact (Nat.floor_le (by positivity)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right HH (sq_nonneg (s^k))])
  let L := ∑' d, momentTerm s d x
  have HC : Tendsto (fun k : ℕ => (∑ j ∈ range (k+2), blockCenterMoment s (X k) j)/(s^k)^2)
      atTop (𝓝 (4*SquareResidual.coef s*L)) := by
    have H := (centered_moment_series_limit s hs v x HV HVb).const_mul 2
    rw [show 2*(2*SquareResidual.coef s*L)=4*SquareResidual.coef s*L by ring] at H
    exact H.congr' (by filter_upwards [hU] with k hk; exact (centered_moment_at_cut s hs u k hk).symm)
  have HE := (normalized_union_error_zero s hs u hU).add (normalized_block_center_error_zero s hs X)
  simp only [add_zero] at HE
  have HP : Tendsto (fun k : ℕ => residualMoment s (X k)/(s^k)^2) atTop (𝓝 (4*SquareResidual.coef s*L)) := by
    have H := HE.add HC
    simp only [zero_add] at H
    refine H.congr (fun k => ?_)
    let T := residualMoment s (X k)
    let A := ∑ j ∈ range (k+2), blockSqrtMoment s (X k) j
    let B := ∑ j ∈ range (k+2), blockCenterMoment s (X k) j
    change (T-A)/(s^k)^2+(A-B)/(s^k)^2+B/(s^k)^2 = T/(s^k)^2
    rw [← add_div,← add_div]
    congr 1
    ring
  have HS : Tendsto (fun k : ℕ => ((X k:ℕ):ℝ)/(s^k)^2) atTop (𝓝 (4*x^2)) := by
    refine ((HV.pow 2).const_mul 4).congr (fun k => ?_)
    change 4*(v k)^2 = _
    unfold v cutPhase
    rw [Real.sq_sqrt (by positivity)]
    ring
  have HF := HP.div HS (by positivity)
  have HL : (4*SquareResidual.coef s*L)/(4*x^2)=momentProfile s x := by
    unfold momentProfile SquareResidual.coef L
    ring
  rw [HL] at HF
  refine HF.congr (fun k => ?_)
  change (residualMoment s (X k)/(s^k)^2)/((X k:ℝ)/(s^k)^2) = _
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (by positivity : s^k ≠ 0)) _ _

end ErdosT3
