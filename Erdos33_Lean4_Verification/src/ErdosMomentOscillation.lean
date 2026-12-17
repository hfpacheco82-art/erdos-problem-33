import ErdosMomentCluster

namespace ErdosT3

open Filter Set
open scoped Topology

set_option maxHeartbeats 850000 in
/-- The newly opened term produces a strict rise from the seam for
    sufficiently small positive offsets, regardless of the older tail. -/
theorem moment_profile_strict_rise {s : ℝ} (hs : 1 < s) :
    ∃ u ∈ Icc 1 s, momentProfile s 1 < momentProfile s u := by
  let T := fun u => ∑' n, momentTerm s n u
  let v := T 1
  let t := min ((s-1)/2) (1/(2*(|v|+1)))
  let u := Real.sqrt (1+t^2)
  have ht : 0 < t := by exact lt_min (by linarith) (by positivity)
  have htS : t ≤ (s-1)/2 := min_le_left _ _
  have htV : t ≤ 1/(2*(|v|+1)) := min_le_right _ _
  have Ht : v*t < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*(|v|+1))).mp htV
    nlinarith only [H,ht,mul_le_mul_of_nonneg_right (le_abs_self v) ht.le]
  have hu : u ∈ Icc 1 s := by
    refine ⟨?_,?_⟩
    · simpa only [Real.sqrt_one] using
        (Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+t^2 by nlinarith))
    · have h : 1+t^2 ≤ s^2 := by
        have h₁ : t+1 ≤ s := by linarith
        nlinarith only [pow_le_pow_left₀ (show 0 ≤ t+1 by positivity) h₁ 2, ht]
      exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by linarith))
  have HU : u^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have htu : T u ≥ t+v := by
    have HS := (moment_profile_analytic hs).1
    have Htail : (∑' n, momentTerm s (n+1) 1) ≤ ∑' n, momentTerm s (n+1) u := by
      exact Summable.tsum_le_tsum (fun n => by
        unfold momentTerm
        gcongr
        exact hu.1)
        ((HS 1 ⟨le_rfl,hs.le⟩).comp_injective (fun a b h => by omega))
        ((HS u hu).comp_injective (fun a b h => by omega))
    have R₁ := (HS 1 ⟨le_rfl,hs.le⟩).sum_add_tsum_nat_add 1
    have Ru := (HS u hu).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at R₁ Ru
    have h₁ : momentTerm s 0 1 = 0 := by norm_num [momentTerm]
    have htu' : momentTerm s 0 u = t := by
      simp only [momentTerm, pow_zero, Nat.mul_zero, one_mul, HU]
      rw [show 1+t^2-1=t^2 by ring,Real.sqrt_sq ht.le]
    rw [h₁,zero_add] at R₁
    rw [htu'] at Ru
    dsimp [T,v]
    rw [← R₁, ← Ru]
    linarith only [Htail]
  refine ⟨u,hu,?_⟩
  have hκ : 0 < Real.sqrt (s^4-1) := Real.sqrt_pos.mpr (by nlinarith [pow_lt_pow_left₀ hs zero_le_one (by decide : 4 ≠ 0)])
  have hstrict : v*u^2 < T u := by
    rw [HU]
    have h : (v*t)*t < 1*t := mul_lt_mul_of_pos_right Ht ht
    nlinarith only [htu,h]
  unfold momentProfile
  simp only [one_pow, div_one]
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by nlinarith : 0 < u^2)]
  change Real.sqrt (s^4-1) * v * u^2 < Real.sqrt (s^4-1) * T u
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left hstrict hκ

end ErdosT3
