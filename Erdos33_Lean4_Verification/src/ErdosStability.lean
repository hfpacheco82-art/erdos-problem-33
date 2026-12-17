import ErdosModular

namespace ErdosT3

open Finset

def shift {m : ℕ} (S : Finset (ZMod m)) (b : ZMod m) :=
  S.map (Equiv.addRight b).toEmbedding

theorem mem_shift {m : ℕ} {S : Finset (ZMod m)} {b x : ZMod m} :
    x ∈ shift S b ↔ x-b ∈ S := by
  constructor
  · intro hx
    obtain ⟨y,hy,e⟩ := mem_map.mp hx
    change y+b=x at e
    simpa [← e] using hy
  · intro hx
    exact mem_map.mpr ⟨x-b,hx,by change x-b+b=x; abel⟩

theorem shift_twice {m : ℕ} (S : Finset (ZMod m)) (a b : ZMod m) :
    shift (shift S a) b = shift S (a+b) := by
  ext x
  simp only [mem_shift]
  rw [show x-b-a=x-(a+b) by abel]

theorem shift_sdiff_union {m : ℕ} (S T : Finset (ZMod m)) (a : ZMod m) :
    shift ((S \ T) ∪ (T \ S)) a =
      (shift S a \ shift T a) ∪ (shift T a \ shift S a) := by
  ext x
  simp only [mem_shift,mem_union,mem_sdiff]

theorem gap_two_stability {m : ℕ} (Q S : Finset (ZMod m))
    (h : ∀ t : ZMod m, Q ⊆ shift S (t^2) ∪ shift S ((t+1)^2)) (j : ZMod m) :
    ((S \ shift S (4*j)) ∪ (shift S (4*j) \ S)).card ≤ 2*(2*S.card-Q.card) := by
  let t := j-1
  let U := shift S (t^2)
  let V := shift S ((t+1)^2)
  let Z := shift S ((t+2)^2)
  have hh : Q ⊆ V ∪ Z := by
    have H := h (t+1)
    convert H using 3 <;> ring
  have B := two_window_symmDiff Q U V Z (by simp [shift,U,V]) (by simp [shift,Z,V]) (h t) hh
  have hcard : (shift ((U \ Z) ∪ (Z \ U)) (-t^2)).card =
      ((U \ Z) ∪ (Z \ U)).card := card_map _
  rw [← hcard,shift_sdiff_union] at B
  have ha : shift U (-t^2) = S := by
    unfold U; rw [shift_twice,add_neg_cancel]
    ext x; simp [mem_shift]
  have hb : shift Z (-t^2) = shift S (4*j) := by
    unfold Z; rw [shift_twice]
    congr 1
    dsimp [t]; ring
  rwa [ha,hb, show V.card=S.card from card_map _] at B

#print axioms gap_two_stability
end ErdosT3
