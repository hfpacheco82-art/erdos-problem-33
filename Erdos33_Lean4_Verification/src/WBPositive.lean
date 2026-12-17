import SquarePositive

namespace ErdosT3.WB
open SquareResidual Finset

/-- Shift the quotient by two before choosing the responsible block.
    The shift guarantees a strictly positive root for both parities. -/
theorem shifted_block (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1 = 1)
    (n : ℕ) (hn : 12 ≤ n) :
    ∃ j a v : ℕ, n/4-2 < b s (j+2) ∧ a ∈ block s j ∧ 0 < v ∧ n=a+v^2 := by
  let z := n/4
  let p := n%4%2
  let c := n%4/2
  have hp : p≤1 := by unfold p; omega
  have hc : c≤1 := by unfold c; omega
  have hz : 3≤z := by unfold z; omega
  obtain ⟨j,hj,hlo,hhi⟩ := scale_exists s hs h1 c (z-2) hc (by omega)
  have hM : 1 ≤ T s j := by
    have H := wpos s hs j
    unfold w at H
    omega
  have hu : z-b s j < T s j*(T s j+p)+2*T s j := by
    have E : (T s j)^2 ≤ T s j*(T s j+p) := by rw [pow_two]; gcongr; omega
    have := Tsq s j
    omega
  obtain ⟨t,i,ht,_,hi,he⟩ := fill_pos (T s j) p hp _ hM le_rfl _ (by omega) hu
  refine ⟨j,lo s j+4*i,2*t+p,hhi,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,by omega,?_⟩
  have E : (2*t+p)^2=4*(t*(t+p))+p := by
    rcases (show p=0 ∨ p=1 by omega) with H|H <;> rw [H] <;> ring
  have H : n=4*z+2*c+p := by unfold z c p; omega
  unfold lo
  rw [hj,E]
  omega

/-- Exact first permanent cutoff for the unmodified positive-square construction. -/
theorem exact_positive_cutoff (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1 = 1) (N : ℕ) :
    (∀ n ≥ N, ∃ a v : ℕ, 0<a ∧ 0<v ∧ A s a ∧ n=a+v^2) ↔ 5 ≤ N := by
  constructor
  · intro H
    by_contra! h
    obtain ⟨a,v,ha,hv,hA,he⟩ := H 4 (by omega)
    have hV : v=1 := by
      by_contra H'
      have hsq := Nat.pow_le_pow_left (show 2≤v by omega) 2
      omega
    rw [hV] at he
    rcases hA with h|h|⟨j,hj⟩
    · omega
    · omega
    have E := (block_bounds _ _ _ hj).1
    unfold lo at E
    have := b_ge_one s (by linarith) j
    omega
  · intro h n hn
    by_cases H : 12≤n
    · obtain ⟨j,a,v,_,ha,hv,he⟩ := shifted_block s hs h1 n H
      have hA : A s a := Or.inr (Or.inr ⟨j,ha⟩)
      exact ⟨a,v,positive_member s hs hA,hv,hA,he⟩
    have h4 : A s 4 := Or.inr (Or.inr ⟨0,mem_image.mpr
      ⟨0,mem_range.mpr (wpos s hs 0),by norm_num [lo,b]⟩⟩)
    have h6 : A s 6 := Or.inr (Or.inr ⟨1,mem_image.mpr
      ⟨0,mem_range.mpr (wpos s hs 1),by norm_num [lo,h1]⟩⟩)
    have hw := wpos s hs 0
    unfold w at hw
    have h8 : A s 8 := Or.inr (Or.inr ⟨0,mem_image.mpr
      ⟨1,mem_range.mpr (by unfold w; omega),by norm_num [lo,b]⟩⟩)
    have ha : 5 ≤ n := by omega
    have hb : n ≤ 11 := by omega
    interval_cases n
    · exact ⟨1,2,by decide,by decide,Or.inl rfl,rfl⟩
    · exact ⟨2,2,by decide,by decide,Or.inr (Or.inl rfl),rfl⟩
    · exact ⟨6,1,by decide,by decide,h6,rfl⟩
    · exact ⟨4,2,by decide,by decide,h4,rfl⟩
    · exact ⟨8,1,by decide,by decide,h8,rfl⟩
    · exact ⟨1,3,by decide,by decide,Or.inl rfl,rfl⟩
    · exact ⟨2,3,by decide,by decide,Or.inr (Or.inl rfl),rfl⟩
end ErdosT3.WB
