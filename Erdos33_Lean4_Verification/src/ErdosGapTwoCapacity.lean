import ErdosStability
import Mathlib.Data.Finset.Sigma

namespace ErdosT3

open Finset
open scoped BigOperators

theorem gap_two_overlap {m : ℕ} (Q S : Finset (ZMod m))
    (h : ∀ t : ZMod m, Q ⊆ shift S (t^2) ∪ shift S ((t+1)^2)) (j : ZMod m) :
    Q.card-S.card ≤ (S ∩ shift S (4*j)).card := by
  let T := shift S (4*j)
  have hc : T.card = S.card := card_map _
  have B := gap_two_stability Q S h j
  change ((S \ T) ∪ (T \ S)).card ≤ 2*(2*S.card-Q.card) at B
  have E : Disjoint (S \ T) (T \ S) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [card_union_of_disjoint E] at B
  have C1 := card_sdiff_add_card_inter S T
  have C2 := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at C2
  have H := (card_le_card (h 0)).trans (card_union_le _ _)
  have H' : Q.card ≤ 2 * S.card := by
    change Q.card ≤ (shift S ((0 : ZMod m)^2)).card +
      (shift S (((0 : ZMod m)+1)^2)).card at H
    simpa [shift,two_mul] using H
  change Q.card-S.card ≤ (S ∩ T).card
  omega

/-- Count a pair of elements of S at most once by their displacement. This
    proves the capacity bound without a classification of cosets of 4Z/mZ. -/
theorem gap_two_capacity {m : ℕ} (Q S : Finset (ZMod m))
    (h : ∀ t : ZMod m, Q ⊆ shift S (t^2) ∪ shift S ((t+1)^2)) :
    Q.card*m ≤ S.card*m + 4*S.card^2 := by
  classical
  let k := (m+3)/4
  let H : Finset (ZMod m) := (range k).image (fun j => ((4*j : ℕ) : ZMod m))
  have hk : H.card = k := by
    rw [Finset.card_image_of_injOn,card_range]
    intro a ha b hb he
    change a ∈ range k at ha
    change b ∈ range k at hb
    have la : 4*a<m := by dsimp [k] at ha; rw [mem_range] at ha; omega
    have lb : 4*b<m := by dsimp [k] at hb; rw [mem_range] at hb; omega
    have G := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt la,ZMod.val_natCast_of_lt lb] at G
    omega
  let C := H.sigma (fun r => S ∩ shift S r)
  have hC : C.card ≤ S.card*S.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun p : Σ _ : ZMod m, ZMod m => (p.2, p.2-p.1))
    · intro p hp
      obtain ⟨_, hp'⟩ := mem_sigma.mp hp
      exact mem_product.mpr ⟨(mem_inter.mp hp').1, mem_shift.mp (mem_inter.mp hp').2⟩
    · rintro ⟨a,x⟩ _ ⟨b,y⟩ _ e
      have ex : x=y := congrArg Prod.fst e
      have ey : x-a=y-b := congrArg Prod.snd e
      subst y
      have ea : a=b := by
        calc
          a = x-(x-a) := by abel
          _ = x-(x-b) := by rw [ey]
          _ = b := by abel
      subst b
      rfl
  have hL : H.card*(Q.card-S.card) ≤ C.card := by
    change _ ≤ (H.sigma _).card
    rw [card_sigma]
    calc
      _ = ∑ r ∈ H, (Q.card-S.card) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro r hr
        obtain ⟨j,_,rfl⟩ := mem_image.mp hr
        push_cast
        exact gap_two_overlap Q S h (j : ZMod m)
  have hmk : m ≤ 4*H.card := by rw [hk]; dsimp [k]; omega
  have hb : m*(Q.card-S.card) ≤ 4*(S.card*S.card) :=
    (Nat.mul_le_mul_right _ hmk).trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 4 (hL.trans hC))
  rcases le_total Q.card S.card with hl|hl
  · exact (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_right _ _)
  · calc
      Q.card*m = S.card*m + m*(Q.card-S.card) := by
        conv_lhs => rw [← Nat.sub_add_cancel hl]
        ring
      _ ≤ S.card*m + 4*S.card^2 := by simpa [pow_two] using Nat.add_le_add_left hb (S.card*m)

#print axioms gap_two_overlap
#print axioms gap_two_capacity
end ErdosT3
