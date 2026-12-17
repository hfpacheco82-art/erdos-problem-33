import ErdosExteriorCapacity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

theorem gap_window_integral_comparison (s : ℝ) (hs : 1 < s) {α β : ℝ}
    (hα : 0 < α) (hβ : α < β) :
    let A := ∫ y in (α^2)..(β^2), gapProfile ((s^2)⁻¹) (Real.sqrt y)
    let B := ∫ x in α..β, gapProfile ((s^2)⁻¹) x
    0 < B ∧ (2*α)*B ≤ A := by
  dsimp only
  let q := (s^2)⁻¹
  let g := gapProfile q
  let f := fun y => g (Real.sqrt y)
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hs (by decide))
  obtain ⟨GP,GC,_⟩ := gap_profile_analytic hq₀ hq₁ hα
  have gC : ContinuousOn g (Set.Icc α β) := GC.mono (fun _ hx => hx.1)
  have hB := intervalIntegral.integral_pos hβ gC (fun x hx => (GP x hx.1.le).le)
    ⟨α,left_mem_Icc.mpr hβ.le,GP α le_rfl⟩
  refine ⟨hB,?_⟩
  have fC : ContinuousOn f ((fun x : ℝ => x^2) '' [[α,β]]) := by
    refine GC.comp Real.continuous_sqrt.continuousOn ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [uIcc_of_le hβ.le] at hx
    rw [Real.sqrt_sq (hα.le.trans hx.1)]
    exact hx.1
  have HE := intervalIntegral.integral_comp_mul_deriv'
    (f:=fun x : ℝ => x^2) (f':=fun x : ℝ => 2*x) (g:=f)
    (fun x _ => by simpa using (hasDerivAt_id x).pow 2) (by fun_prop) fC
  have hsq (x : ℝ) (hx : x ∈ [[α,β]]) : (f ∘ fun x => x^2) x = g x := by
    rw [uIcc_of_le hβ.le] at hx
    simp [f,Real.sqrt_sq (hα.le.trans hx.1)]
  have HC : (∫ x in α..β, g x*(2*x)) = ∫ y in (α^2)..(β^2), f y := by
    rw [← HE]
    exact intervalIntegral.integral_congr (fun x hx => by rw [hsq x hx])
  have HF : IntervalIntegrable (fun x => g x*(2*x)) volume α β := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hβ.le]
    exact gC.mul (by fun_prop)
  have HG : IntervalIntegrable (fun x => (2*α)*g x) volume α β := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hβ.le]
    exact continuousOn_const.mul gC
  have H := intervalIntegral.integral_mono_on hβ.le HG HF (fun x hx => by
    calc
      _ = g x*(2*α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx.1]) (GP x hx.1).le)
  rw [intervalIntegral.integral_const_mul,HC] at H
  exact H

theorem exterior_gap_cover_card (s : ℝ) (k : ℕ) (D : Finset ℕ) (a b : ℝ)
    (hD : ∀ t ∈ originalExteriorGapSet s k a b, ∃ c ∈ D, ∃ u : ℕ, originalTarget s k t = c+u^2) :
    (originalExteriorGapSet s k a b).card ≤ ∑ c ∈ D, (originalExteriorHits s k c a b).card := by
  classical
  apply (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro t ht
  obtain ⟨c,hc,u,hu⟩ := hD t ht
  exact Finset.mem_biUnion.mpr ⟨c,hc,by
    simp only [originalExteriorHits,Finset.mem_filter]
    exact ⟨ht,u,hu⟩⟩

theorem original_width_scale (s : ℝ) (hs : 4/3 ≤ s) :
    Tendsto (fun k : ℕ => (SquareResidual.w s k:ℝ)/s^k) atTop (𝓝 (2*SquareResidual.coef s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have H := (SquareResidual.invscale s hs).const_mul (4:ℝ)
  rw [mul_zero] at H
  filter_upwards [(tendsto_order.mp H).2 ε hε] with k hk
  have hR : 0 < s^k := pow_pos (by linarith) _
  rw [Real.dist_eq]
  have HE : (SquareResidual.w s k:ℝ)/s^k-2*SquareResidual.coef s =
      ((SquareResidual.w s k:ℝ)-2*SquareResidual.coef s*s^k)/s^k := by
    field_simp [hR.ne']
    ring
  rw [HE,abs_div,abs_of_pos hR]
  exact (div_le_div_of_nonneg_right (SquareResidual.width_error s hs k) hR.le).trans_lt
    (by simpa only [mul_one_div] using hk)

/-- Localized replacement rigidity in its nonvacuous coverage contract.
    A subquadratic envelope is around the original block origin, not merely
    a bound on the diameter at an arbitrary location. The conclusion is the
    strict-eventual formulation of liminf ≥ 1. -/
theorem localized_replacement_rigidity (s : ℝ) (hs : 4/3 ≤ s)
    (D : ℕ → Finset ℕ) (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k)
    (hUt : Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0))
    (hnear : ∀ᶠ k : ℕ in atTop, ∀ c ∈ D k, |(c:ℝ)-4*SquareResidual.b s k| ≤ U k)
    (hcover : ∀ A B, 0 < A → A < B → B < s^4-1 → ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ originalExteriorGapSet s k A B, ∃ c ∈ D k, ∃ u : ℕ, originalTarget s k t=c+u^2) :
    ∀ q < (1:ℝ), ∀ᶠ k : ℕ in atTop, q < ((D k).card:ℝ)/SquareResidual.w s k := by
  intro q hq
  have hs' : 1 < s := by linarith
  let κ := SquareResidual.coef s
  have hkappa : 0 < κ := SquareResidual.coef_pos s hs
  obtain ⟨α,hαm,hακ⟩ := exists_between (max_lt hkappa (by nlinarith only [mul_pos (sub_pos.mpr hq) hkappa]) :
    max 0 (q*κ) < κ)
  have hα : 0 < α := (le_max_left ..).trans_lt hαm
  have hqα : q*κ < α := (le_max_right ..).trans_lt hαm
  obtain ⟨β,hβ,hβκ⟩ := exists_between hακ
  have ha : 0 < α^2 := sq_pos_of_pos hα
  have hab : α^2 < β^2 := pow_lt_pow_left₀ hβ hα.le (by decide)
  have hb : β^2 < s^4-1 := by
    have H := pow_lt_pow_left₀ hβκ (hα.trans hβ).le (show 2 ≠ 0 by decide)
    have HK : κ^2=s^4-1 := Real.sq_sqrt (Real.sqrt_pos.mp hkappa).le
    exact H.trans_eq HK
  let A := ∫ y in (α^2)..(β^2), gapProfile ((s^2)⁻¹) (Real.sqrt y)
  let B := ∫ x in α..β, gapProfile ((s^2)⁻¹) x
  have ⟨hB,hAB⟩ := gap_window_integral_comparison s hs' hα hβ
  obtain ⟨r,hrm,hrα⟩ := exists_between (max_lt (by linarith) (by linarith : 2*q*κ < 2*α) :
    max 0 (2*q*κ) < 2*α)
  have hr : 0 < r := (le_max_left ..).trans_lt hrm
  have hqr : q*(2*κ) < r := by linarith [lt_of_le_of_lt (le_max_right 0 (2*q*κ)) hrm]
  have hB' : B < A/r := (lt_div_iff₀ hr).2 (by
    have H := (mul_lt_mul_of_pos_right hrα hB).trans_le hAB
    linarith only [H])
  obtain ⟨M,hM,hMA⟩ := exists_between hB'
  have hM0 : 0 < M := hB.trans hM
  have hMA' : r*M < A := by
    have H := (lt_div_iff₀ hr).mp hMA
    linarith only [H]
  have hδ : 0 < M-B := sub_pos.mpr hM
  have Hcap := exterior_substitute_capacity s hs U hU hUt hα hβ (M-B) hδ
  have HA := (tendsto_order.mp (original_exterior_gap_density s hs ha hab hb)).1 (r*M) hMA'
  have HW := (tendsto_order.mp ((original_width_scale s hs).const_mul q)).2 r hqr
  filter_upwards [hnear,hcover _ _ ha hab hb,Hcap,HA,HW] with k hn hc hcap hA hW
  have hR : 0 < s^k := pow_pos (by linarith) _
  have HE (c : ℕ) (hc : c ∈ D k) :
      ((originalExteriorHits s k c (α^2) (β^2)).card:ℝ) ≤ M*s^k := by
    apply (div_le_iff₀ hR).mp
    have H := hcap c (hn c hc)
    change _ ≤ B + (M-B) at H
    simpa using H
  have HD := exterior_gap_cover_card s k (D k) (α^2) (β^2) hc
  have HD' : ((originalExteriorGapSet s k (α^2) (β^2)).card:ℝ) ≤
      ∑ c ∈ D k, ((originalExteriorHits s k c (α^2) (β^2)).card:ℝ) := by exact_mod_cast HD
  have H := HD'.trans (sum_le_sum HE)
  rw [sum_const,nsmul_eq_mul] at H
  have H' := (lt_div_iff₀ (sq_pos_of_pos hR)).mp hA
  have H'' : r*s^k < ((D k).card:ℝ) := by
    apply lt_of_mul_lt_mul_right _ (mul_nonneg hM0.le hR.le)
    nlinarith only [H,H']
  have HW' := (div_lt_iff₀ hR).mp (show q*(SquareResidual.w s k:ℝ)/s^k < r by
    simpa [mul_div_assoc] using hW)
  exact (lt_div_iff₀ (by exact_mod_cast SquareResidual.wpos s hs k)).2 (HW'.trans H'')

end ErdosT3
