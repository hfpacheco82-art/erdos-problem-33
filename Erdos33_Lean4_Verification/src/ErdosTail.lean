import ErdosDiscrete

namespace ErdosT3

open Finset

/-- An arithmetic cover of two even target classes can be cut into separate
    subcovers without any assumption on the residues of the substitute set. -/
theorem split_cover_arbitrary_residues (W0 W2 D : Finset ℕ)
    (h0 : ∀ n ∈ W0, n % 4 = 0) (h2 : ∀ n ∈ W2, n % 4 = 2)
    (hc : ∀ n ∈ W0 ∪ W2, ∃ c ∈ D, ∃ t : ℕ, n = c+t^2) :
    ∃ D0 D2 : Finset ℕ, D0 ⊆ D ∧ D2 ⊆ D ∧ Disjoint D0 D2 ∧
      (∀ n ∈ W0, ∃ c ∈ D0, ∃ t : ℕ, n = c+t^2) ∧
      (∀ n ∈ W2, ∃ c ∈ D2, ∃ t : ℕ, n = c+t^2) ∧
      D0.card + D2.card ≤ D.card := by
  classical
  let D0 := D.filter (fun c => ∃ n ∈ W0, ∃ t : ℕ, n=c+t^2)
  let D2 := D.filter (fun c => ∃ n ∈ W2, ∃ t : ℕ, n=c+t^2)
  have Hd : Disjoint D0 D2 := by
    refine Finset.disjoint_left.mpr ?_
    intro c ha hb
    obtain ⟨n, hn, u, hu⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨m, hm, v, hv⟩ := (Finset.mem_filter.mp hb).2
    exact no_common_shift n m c u v (h0 n hn) (h2 m hm) hu hv
  refine ⟨D0,D2,filter_subset _ _,filter_subset _ _,Hd,?_,?_,?_⟩
  · intro n hn
    obtain ⟨c, hc', t, ht⟩ := hc n (mem_union_left W2 hn)
    exact ⟨c, mem_filter.mpr ⟨hc',n,hn,t,ht⟩, t, ht⟩
  · intro n hn
    obtain ⟨c, hc', t, ht⟩ := hc n (mem_union_right W0 hn)
    exact ⟨c, mem_filter.mpr ⟨hc',n,hn,t,ht⟩, t, ht⟩
  · rw [← card_union_of_disjoint Hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

/-- Uniform discrete tail certificate: over a target window with a common 
    bound R on the roots, the total number covered by a collection of earlier
    offsets is at most the number of offsets times R+1. No discrepancy
    estimate or independence assumption is needed for this bound. -/
theorem square_window_tail_card (A W : Finset ℕ) (R : ℕ)
    (hh : ∀ n ∈ W, ∃ a ∈ A, ∃ u ≤ R, n = a+u^2) :
    W.card ≤ A.card * (R+1) := by
  classical
  let f : ℕ × ℕ → ℕ := fun p => p.1 + p.2^2
  have H : W ⊆ (A ×ˢ range (R+1)).image f := by
    intro n hn
    obtain ⟨a, ha, u, hu, he⟩ := hh n hn
    exact mem_image.mpr ⟨(a,u), mem_product.mpr ⟨ha,mem_range.mpr (by omega)⟩, he.symm⟩
  exact (card_le_card H).trans (card_image_le.trans (by simp))

/-- Normalization of all admissible residues at an even target, including the
    two residues other than the original family. -/
theorem even_target_normalization (z e c u : ℤ)
    (hu : 0 ≤ u) (he : 4*z+2*e = c+u^2) :
    ∃ p t : ℤ, (p = 0 ∨ p = 1) ∧ 0 ≤ t ∧ u = 2*t+p ∧
      4*(z-t*(t+p)) = c+p-2*e := by
  let p := u % 2
  let t := u / 2
  have hp : p = 0 ∨ p = 1 := by dsimp [p]; omega
  have ht : 0 ≤ t := by dsimp [t]; omega
  have H : u = 2*t+p := by dsimp [t,p]; omega
  have hpp : p^2 = p := by rcases hp with h|h <;> simp [h]
  refine ⟨p,t,hp,ht,H,?_⟩
  rw [H] at he
  nlinarith only [he,hpp]

#print axioms split_cover_arbitrary_residues
#print axioms square_window_tail_card
#print axioms even_target_normalization
end ErdosT3
