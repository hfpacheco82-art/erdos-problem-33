import ErdosMoments

namespace ErdosT3

open Finset
open scoped BigOperators

def collisionOffset (p t h : ℕ) : ℕ := h*(2*t+h+p)

def rootPairFiber (w p t h : ℕ) : Finset (ℕ × ℕ) :=
  (range w ×ˢ range w).filter
    (fun ij => ij.1+(t+h)*(t+h+p)=ij.2+t*(t+p))

theorem pair_fiber_count (w p t h : ℕ) :
    (rootPairFiber w p t h).card = w-collisionOffset p t h := by
  let d := collisionOffset p t h
  let f : ℕ ↪ ℕ × ℕ := ⟨fun i => (i,i+d), fun _ _ H => congrArg Prod.fst H⟩
  have H : (t+h)*(t+h+p) = t*(t+p)+d := by dsimp [d,collisionOffset]; ring
  have E : rootPairFiber w p t h = (range (w-d)).map f := by
    ext ⟨i,j⟩
    simp only [rootPairFiber, mem_filter,mem_product, mem_range, mem_map]
    constructor
    · rintro ⟨⟨hi,hj⟩,he⟩
      rw [H] at he
      refine ⟨i, by omega, ?_⟩
      change (i,i+d) = (i,j)
      congr 1
      omega
    · rintro ⟨k,hk,h⟩
      change (k,k+d) = (i,j) at h
      have hi := congrArg Prod.fst h
      have hj := congrArg Prod.snd h
      simp only [Prod.fst,Prod.snd] at hi hj
      rw [H]
      omega
  rw [E,card_map,card_range]

theorem collision_finite_support (w p t h : ℕ) (hh : 0<h)
    (hout : w≤h ∨ w≤t) : rootPairFiber w p t h = ∅ := by
  apply card_eq_zero.mp
  rw [pair_fiber_count, Nat.sub_eq_zero_iff_le]
  have H : 1 ≤ 2*t+h+p := by omega
  have hhd : h ≤ collisionOffset p t h := by
    unfold collisionOffset
    exact Nat.le_mul_of_pos_right _ (by omega)
  have htd : t ≤ collisionOffset p t h := by
    unfold collisionOffset
    exact (show t ≤ 2*t+h+p by omega).trans (Nat.le_mul_of_pos_left _ hh)
  rcases hout with U|U
  · exact U.trans hhd
  · exact U.trans htd

/-- Finite internal energy without any horizon cut, after orienting each
    unordered collision by the unique increasing order of its distinct roots. -/
def internalEnergy (w p : ℕ) : ℕ :=
  ∑ h ∈ Ico 1 w, ∑ t ∈ range w, (rootPairFiber w p t h).card

theorem internal_energy_count (w p : ℕ) :
    internalEnergy w p =
      ∑ h ∈ Ico 1 w, ∑ t ∈ range w, (w-h*(2*t+h+p)) := by
  simp only [internalEnergy, pair_fiber_count,collisionOffset]

#print axioms pair_fiber_count
#print axioms collision_finite_support
#print axioms internal_energy_count
end ErdosT3
