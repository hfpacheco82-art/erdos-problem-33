import ErdosGapTwoCapacity

namespace ErdosT3

open Finset

theorem gap_two_saturation {m : ℕ} (Q S : Finset (ZMod m))
    (h : ∀ t : ZMod m, Q ⊆ shift S (t^2) ∪ shift S ((t+1)^2))
    (heq : Q.card=2*S.card) :
    (∀ j : ZMod m, shift S (4*j)=S) ∧ Q=S∪shift S 1 := by
  refine ⟨?_,?_⟩
  · intro j
    let T := shift S (4*j)
    have H := gap_two_stability Q S h j
    change ((S \ T) ∪ (T \ S)).card ≤ 2*(2*S.card-Q.card) at H
    rw [heq,Nat.sub_self,mul_zero] at H
    have H0 : (S \ T) ∪ (T \ S) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero H)
    change T=S
    apply le_antisymm
    · intro x hx
      by_cases hne : x ∈ S
      · exact hne
      · have hb : x ∈ (S \ T) ∪ (T \ S) :=
          mem_union_right (S \ T) (mem_sdiff.mpr ⟨hx,hne⟩)
        rw [H0] at hb
        exact (not_mem_empty x hb).elim
    · intro x hx
      by_cases hne : x ∈ T
      · exact hne
      · have hb : x ∈ (S \ T) ∪ (T \ S) :=
          mem_union_left (T \ S) (mem_sdiff.mpr ⟨hx,hne⟩)
        rw [H0] at hb
        exact (not_mem_empty x hb).elim
  · have H0 : Q ⊆ S∪shift S 1 := by
      simpa [show shift S 0=S by ext x; simp [mem_shift]] using h 0
    have hC := card_union_le S (shift S 1)
    rw [show (shift S 1).card=S.card from card_map _,← two_mul,← heq] at hC
    exact eq_of_subset_of_card_le H0 hC

theorem gap_two_single_residue_class {m : ℕ} (Q S : Finset (ZMod m))
    (hn : S.Nonempty) (hm : m=4*S.card)
    (h : ∀ t : ZMod m, Q ⊆ shift S (t^2) ∪ shift S ((t+1)^2))
    (heq : Q.card=2*S.card) :
    ∃ a : ZMod m, S=(range S.card).image (fun j => a+((4*j : ℕ):ZMod m)) ∧
      Q=S∪shift S 1 := by
  obtain ⟨a,ha⟩ := hn
  refine ⟨a,?_,(gap_two_saturation Q S h heq).2⟩
  let f := fun j : ℕ => a+((4*j : ℕ):ZMod m)
  have HI : (range S.card).image f ⊆ S := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have Hs := (gap_two_saturation Q S h heq).1 (j : ZMod m)
    have E : f j ∈ shift S (4*(j : ZMod m)) := by
      apply mem_shift.mpr
      simpa [f,Nat.cast_mul] using ha
    rwa [Hs] at E
  have HC : ((range S.card).image f).card=S.card := by
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    have hi' : i<S.card := mem_range.mp hi
    have hj' : j<S.card := mem_range.mp hj
    have he' : ((4*i:ℕ):ZMod m)=((4*j:ℕ):ZMod m) := add_left_cancel he
    have Hval := congrArg ZMod.val he'
    rw [ZMod.val_natCast_of_lt (by omega : 4*i<m),ZMod.val_natCast_of_lt (by omega : 4*j<m)] at Hval
    omega
  exact (eq_of_subset_of_card_le HI HC.ge).symm

#print axioms gap_two_saturation
#print axioms gap_two_single_residue_class
end ErdosT3
