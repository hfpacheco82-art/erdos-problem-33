import ErdosDiscrete
import Mathlib.NumberTheory.Divisors

namespace ErdosT3

open Finset

/-- Each fixed substitute covers at most one owner-root pair per positive
    divisor of its nonzero displacement from that owner. -/
theorem divisor_capacity (a c : ℤ) (hne : a ≠ c) (W : Finset (ℤ × ℤ))
    (hW : ∀ p ∈ W, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a+p.1^2 = c+p.2^2) :
    W.card ≤ (c-a).natAbs.divisors.card := by
  let f := fun p : ℤ × ℤ => (p.1-p.2).natAbs
  have hab (p : ℤ × ℤ) (hp : p ∈ W) :
      (p.1-p.2)*(p.1+p.2) = c-a := by nlinarith only [(hW p hp).2.2]
  have HS (p : ℤ × ℤ) (hp : p ∈ W) : 0 < p.1+p.2 := by
    obtain ⟨u,v,w⟩ := hW p hp
    by_contra! h
    have e1 : p.1=0 := by omega
    have e2 : p.2=0 := by omega
    exact hne (by simpa [e1,e2] using w)
  apply card_le_card_of_injOn f
  · intro p hp
    apply Nat.mem_divisors.mpr
    refine ⟨⟨(p.1+p.2).natAbs, ?_⟩, ?_⟩
    · rw [← Int.natAbs_mul, hab p hp]
    · omega
  · intro p hp r hr E
    have H : p.1-p.2 = r.1-r.2 := by
      change (p.1-p.2).natAbs=(r.1-r.2).natAbs at E
      rcases Int.natAbs_eq_natAbs_iff.mp E with e|e
      · exact e
      · exfalso
        have hprod : (p.1-p.2)*((p.1+p.2)+(r.1+r.2)) = 0 := by
          calc
            _ = (p.1-p.2)*(p.1+p.2) - (r.1-r.2)*(r.1+r.2) := by rw [e]; ring
            _ = 0 := by rw [hab p hp,hab r hr,sub_self]
        rcases mul_eq_zero.mp hprod with K|K
        · have hh := hab p hp
          rw [K,zero_mul] at hh
          exact hne (by omega)
        · linarith [HS p hp, HS r hr]
    obtain ⟨U,V⟩ := factor_owner_injective a c p.1 p.2 r.1 r.2
      (hW p hp).2.2 (hW r hr).2.2 hne H
    exact Prod.ext U V

#print axioms divisor_capacity
end ErdosT3
