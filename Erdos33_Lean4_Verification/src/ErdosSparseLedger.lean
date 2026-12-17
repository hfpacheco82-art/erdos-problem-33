import ErdosJointPrivateLimit

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem geometric_small_ledger (s : ℝ) (hs : 4/3 ≤ s) (g : ℕ → ℝ)
    (hg : ∀ j, 0 ≤ g j)
    (HL : Tendsto (fun j => g j/s^j) atTop (𝓝 0)) (c : ℕ) :
    Tendsto (fun k : ℕ => (∑ j ∈ range (k+c), g j)/s^k) atTop (𝓝 0) := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : 0 < s-1 := by linarith
  let Q := s^c/(s-1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let e := δ/(4*Q)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨K,HK⟩ := eventually_atTop.mp ((tendsto_order.mp HL).2 e he)
  let B := ∑ j ∈ range K, g j
  have HB : Tendsto (fun k : ℕ => B*(1/s^k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (SquareResidual.invscale s hs).const_mul B
  filter_upwards [(tendsto_order.mp HB).2 (δ/2) (by positivity)] with k hk
  have HG (j : ℕ) : g j ≤ (if j<K then g j else 0)+e*s^j := by
    by_cases h : j<K
    · rw [if_pos h]
      have hn : 0 ≤ e*s^j := by positivity
      linarith
    · rw [if_neg h,zero_add]
      exact ((div_lt_iff₀ (pow_pos hs₀ _)).mp (HK j (Nat.le_of_not_gt h))).le
  have H := sum_le_sum (s:=range (k+c)) (fun j _ => HG j)
  rw [sum_add_distrib,← sum_filter,← mul_sum,geom_sum_eq (by linarith : s≠1)] at H
  have Hsub : (range (k+c)).filter (fun j => j<K) ⊆ range K := by
    intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  have H₀ := sum_le_sum_of_subset_of_nonneg Hsub (fun j _ _ => hg j)
  change _ ≤ B at H₀
  have HR : e*((s^(k+c)-1)/(s-1)) ≤ e*Q*s^k := by
    unfold Q
    rw [pow_add]
    calc
      _ ≤ e*((s^k*s^c)/(s-1)) := by gcongr; linarith
      _ = _ := by ring
  have HSum : ∑ j ∈ range (k+c), g j ≤ B+e*Q*s^k := by linarith only [H,H₀,HR]
  have HE : e*Q = δ/4 := by dsimp [e]; field_simp [hQ.ne'] <;> ring
  have hp := pow_pos hs₀ k
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (sum_nonneg (fun _ _ => hg _)) hp.le)]
  calc
    _ ≤ (B+e*Q*s^k)/s^k := div_le_div_of_nonneg_right HSum hp.le
    _ = B*(1/s^k)+δ/4 := by rw [HE,add_div,mul_div_cancel_right₀ _ hp.ne',div_eq_mul_one_div B]
    _ < δ := by linarith only [hk,hδ]

end ErdosT3
