import ErdosDiscrete
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.NumberTheory.SumFourSquares

namespace ErdosT3

set_option maxHeartbeats 1500000

open Finset
open scoped Pointwise

/-- Uniformly eligible residue targets, expressed as a sumset of translates
    by negative squares. This is the arithmetic capacity obstruction, not 
    the separate asymptotic cost comparison. -/
theorem gap_one_capacity (m : ℕ) [NeZero m] (Q S : Finset (ZMod m))
    (h : ∀ q ∈ Q, ∀ t : ZMod m, q - t^2 ∈ S) :
    m * Q.card^3 ≤ S.card^4 := by
  classical
  by_cases hq : Q.Nonempty
  · let B : Finset (ZMod m) := (univ : Finset (ZMod m)).image (fun t => -t^2)
    have hB (t : ZMod m) : -t^2 ∈ B := mem_image.mpr ⟨t,mem_univ _,rfl⟩
    have hu : 4 • B = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares (-x).val
      have ha := ZMod.natCast_zmod_val (-x)
      have he' : (a : ZMod m)^2 + (b : ZMod m)^2 + (c : ZMod m)^2 + (d : ZMod m)^2 = -x := by
        calc
          _ = (((a^2+b^2+c^2+d^2 : ℕ)) : ZMod m) := by push_cast; rfl
          _ = ((-x).val : ZMod m) := congrArg (fun n : ℕ => (n : ZMod m)) he
          _ = -x := ha
      have hx : x = (-(a : ZMod m)^2 + (-(b : ZMod m)^2 + (-(c : ZMod m)^2 + (-(d : ZMod m)^2)))) := by
        calc
          x = -(-x) := (neg_neg x).symm
          _ = _ := by rw [← he']; ring
      rw [hx, show (4:ℕ) • B = B + (B + (B + B)) by abel]
      exact mem_add.mpr ⟨_,hB a,_,mem_add.mpr ⟨_,hB b,_,mem_add.mpr
        ⟨_,hB c,_,hB d,rfl⟩,rfl⟩,rfl⟩
    have hsub : Q + B ⊆ S := by
      intro x hx
      obtain ⟨q,hq',b,hb,rfl⟩ := mem_add.mp hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hb
      exact (by simpa only [sub_eq_add_neg] using h q hq' t)
    have H := pluennecke_ruzsa_inequality_nsmul_add hq B 4
    rw [hu,card_univ,ZMod.card] at H
    have H' : (m:ℚ) ≤ ((Q+B).card / (Q.card:ℚ))^4 * Q.card := by exact_mod_cast H
    have hqpos : (0:ℚ) < Q.card := by exact_mod_cast hq.card_pos
    rw [div_pow] at H'
    have HH : (m:ℚ) * (Q.card:ℚ)^4 ≤ ((Q+B).card:ℚ)^4 * Q.card := by
      apply (le_div_iff₀ (pow_pos hqpos 4)).mp
      rwa [div_mul_eq_mul_div] at H'
    have hsmall : (m:ℚ) * (Q.card:ℚ)^3 ≤ ((Q+B).card:ℚ)^4 := by
      apply le_of_mul_le_mul_right _ hqpos
      calc
        _ = (m:ℚ) * (Q.card:ℚ)^4 := by ring
        _ ≤ _ := HH
    have Hnat : m * Q.card^3 ≤ (Q+B).card^4 := by exact_mod_cast hsmall
    exact Hnat.trans (Nat.pow_le_pow_left (card_le_card hsub) 4)
  · rw [not_nonempty_iff_eq_empty.mp hq]
    simp

/-- Three successive local windows imply exact finite near-invariance,
    with deficit measured in occurrences, before passage to any limit. -/
theorem two_window_symmDiff {α : Type*} [DecidableEq α] (Q U V Z : Finset α)
    (huv : U.card = V.card) (hzv : Z.card = V.card)
    (h1 : Q ⊆ U ∪ V) (h2 : Q ⊆ V ∪ Z) :
    ((U \ Z) ∪ (Z \ U)).card ≤ 2*(2*V.card-Q.card) := by
  have H := stability_intersection Q U V Z h1 h2
  have e1 := card_sdiff_add_card_inter U Z
  have e2 := card_sdiff_add_card_inter Z U
  rw [inter_comm Z U] at e2
  have k := card_union_le (U \ Z) (Z \ U)
  omega

#print axioms gap_one_capacity
#print axioms two_window_symmDiff

end ErdosT3
