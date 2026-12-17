import ErdosOriginalFamily

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

/-- Interior offsets need not be separated from both block endpoints by
    the full width. Only distances from the given owner enter. -/
theorem owner_unique_in_block {w i t j u : ℕ} (hi : i < w) (hj : j < w)
    (ht : 0 < t) (hL : i < 2*t+1) (hR : w-1-i < 2*t-1)
    (H : i+t^2=j+u^2) :
    i=j ∧ t=u := by
  rcases lt_trichotomy t u with h|rfl|h
  · have Hgap := Nat.pow_le_pow_left (show t+1≤u by omega) 2
    rw [show (t+1)^2=t^2+2*t+1 by ring] at Hgap
    omega
  · exact ⟨by omega,rfl⟩
  · let r := t-1
    have Hgap := Nat.pow_le_pow_left (show u≤r by dsimp [r]; omega) 2
    have HE : r^2+2*t=t^2+1 := by
      have hh : t = r+1 := by dsimp [r]; omega
      rw [hh]
      ring
    omega

end ErdosT3
