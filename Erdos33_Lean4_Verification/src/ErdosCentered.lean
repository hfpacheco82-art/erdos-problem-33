import ErdosModular

namespace ErdosT3

open Finset

/-- Centering one interval of eligible roots gives the exact cardinality
    obstruction for every finite modulus and every integer gap bound. -/
theorem centered_window_capacity (m g : ℕ) (Q S : Finset (ZMod m))
    (h : ∀ t : ℤ, ∀ q ∈ Q, ∃ i : ℕ, i < g ∧ q - (((t+i : ℤ) : ZMod m)^2) ∈ S) :
    Q.card ≤ (g/2+1)*S.card := by
  classical
  let f : ℕ × ZMod m → ZMod m := fun p => p.2+(p.1 : ZMod m)^2
  have H : Q ⊆ (range (g/2+1) ×ˢ S).image f := by
    intro q hq
    let a : ℤ := -(g/2 : ℕ)
    obtain ⟨i,hi,hs⟩ := h a q hq
    let z : ℤ := a+i
    have hz : z.natAbs ≤ g/2 := by dsimp [z,a]; omega
    have he : ((z.natAbs : ZMod m)^2) = ((z : ZMod m)^2) := by
      have hh : (z.natAbs : ℤ)^2 = z^2 := by
        rw [← Int.abs_eq_natAbs, sq_abs]
      simpa only [Int.cast_pow,Int.cast_natCast] using congrArg (fun u : ℤ => (u : ZMod m)) hh
    refine mem_image.mpr ⟨(z.natAbs,q-(z : ZMod m)^2), mem_product.mpr ⟨mem_range.mpr (by omega),hs⟩, ?_⟩
    change q-(z : ZMod m)^2+(z.natAbs : ZMod m)^2 = q
    rw [he]
    abel
  exact (card_le_card H).trans (card_image_le.trans (by simp))

#print axioms centered_window_capacity
end ErdosT3
