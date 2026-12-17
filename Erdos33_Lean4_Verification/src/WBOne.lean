import WBThreshold
namespace ErdosT3.WB
open SquareResidual Filter Finset
open scoped Topology
/-- Use a zero quotient shift for odd roots, a unit shift for even ones. -/
theorem parity_shift (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1=1) (n : ℕ) (hn : 8≤n) :
    ∃ j a v : ℕ, n/4-(1-n%4%2)<b s (j+2) ∧ j%2=n%4/2 ∧
      a ∈ block s j ∧ 0 < v ∧ n=a+v^2 := by
  let z := n/4
  let p := n%4%2
  let c := n%4/2
  have hp : p≤1 := by unfold p; omega
  have hc : c≤1 := by unfold c; omega
  have hz : 2≤z := by unfold z; omega
  obtain ⟨j,hj,hlo,hhi⟩ := scale_exists s hs h1 c (z-(1-p)) hc (by omega)
  let M := T s j
  have hM : 1 ≤ M := by
    have H := wpos s hs j
    unfold w at H
    unfold M
    omega
  have hu : z-b s j < M*(M+p)+2*M := by
    have E : M^2 ≤ M*(M+p) := by rw [pow_two]; gcongr; omega
    have H : b s (j+2)-b s j ≤ M^2 := Tsq s j
    omega
  have H : ∃ t i : ℕ, 0<2*t+p ∧ i<2*M ∧ z-b s j=t*(t+p)+i := by
    by_cases h : p=0
    · obtain ⟨t,i,ht,_,hi,he⟩ := fill_pos M p hp _ hM le_rfl _ (by omega) hu
      exact ⟨t,i,by omega,hi,he⟩
    · obtain ⟨t,i,_,hi,he⟩ := fill M p hM hp _ le_rfl _ hu
      exact ⟨t,i,by omega,hi,he⟩
  obtain ⟨t,i,ht,hi,he⟩ := H
  refine ⟨j,lo s j+4*i,2*t+p,hhi,hj,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,ht,?_⟩
  have E : (2*t+p)^2=4*(t*(t+p))+p := by
    rcases (show p=0 ∨ p=1 by omega) with H|H <;> rw [H] <;> ring
  have H : n=4*z+2*c+p := by unfold z c p; omega
  unfold lo
  rw [hj,E]
  omega

theorem critical_single_hole (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1=1) (k n : ℕ)
    (hn : 4*b s (k+2) ≤ n) (hne : n ≠ lo s (k+2)) :
    ∃ c v : ℕ, ExteriorOffset s k c ∧ 0<v ∧ n=c+v^2 := by
  have hg : 2 ≤ b s (k+2) := by
    have hh := pow_le_pow_right₀ (show 1≤s by linarith) (show 2≤k+2 by omega)
    have h : (2:ℝ) ≤ (s^(k+2))^2 := by
      have h' : (4/3:ℝ)^2 ≤ s^(k+2) := (pow_le_pow_left₀ (by norm_num) hs 2).trans hh
      nlinarith
    exact Nat.le_floor (by norm_num; exact h)
  obtain ⟨j,a,v,hj,hp,ha,hv,he⟩ := parity_shift s hs h1 n (by omega)
  have hne' : j≠k := by intro e; subst j; unfold lo at hne; omega
  exact ⟨a,v, Or.inr (Or.inr ⟨j,hne',ha⟩),hv,he⟩

/-- Keeping at most one element of the removed block is enough, even with no
    exceptions and strictly positive squares at the exact critical floor. -/
theorem critical_one (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1=1) (k : ℕ) :
    ∃ c ∈ block s k, ∀ n ≥ 4*b s (k+2), ∃ a v : ℕ,
      (ExteriorOffset s k a ∨ a=c) ∧ 0<v ∧ n=a+v^2 := by
  have hm := wpos s hs k
  unfold w at hm
  let D := b s (k+2)-b s k
  have hD : 1≤D := by
    by_contra! h
    have h0 : D=0 := by omega
    unfold T at hm
    unfold D at h0
    simp [h0] at hm
  have htt : D ≤ (T s k)^2 := Tsq s k
  obtain ⟨t,i,ht,_,hi,he⟩ := fill_pos (T s k) 0 (by decide) _ (by omega) le_rfl D hD
    (by rw [add_zero,← pow_two]; omega)
  refine ⟨lo s k+4*i,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,?_⟩
  intro n hn
  by_cases h : n=lo s (k+2)
  · refine ⟨lo s k+4*i,2*t,Or.inr rfl,by omega,?_⟩
    rw [h,mul_pow,pow_two t]
    unfold lo
    unfold D at hD he
    rw [add_zero] at he
    norm_num
    omega
  · obtain ⟨a,v,ha,hv,he'⟩ := critical_single_hole s hs h1 k n hn h
    exact ⟨a,v,Or.inl ha,hv,he'⟩
end ErdosT3.WB
