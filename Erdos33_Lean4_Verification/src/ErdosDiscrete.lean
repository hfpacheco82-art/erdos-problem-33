import SquarePositive

namespace ErdosT3
open Finset

-- E01/E07: exact modular separation.  No finite-range restriction.
theorem square_mod_four (t : ℕ) : t^2 % 4 = 0 ∨ t^2 % 4 = 1 := by
  have E : t^2 % 4 = ((t%4)^2)%4 := by
    rw [pow_two, pow_two, Nat.mul_mod]
  have H : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases H with h|h|h|h <;> rw [E,h] <;> decide

theorem no_cross_family (a b u v : ℕ) (ha : a%4=0) (hb : b%4=2) :
    a+u^2 ≠ b+v^2 := by
  intro h
  have E := congrArg (fun n : ℕ => n%4) h
  change (a+u^2)%4 = (b+v^2)%4 at E
  rw [Nat.add_mod a, Nat.add_mod b,ha,hb] at E
  rcases square_mod_four u with hu|hu <;> rcases square_mod_four v with hv|hv <;>
    rw [hu,hv] at E <;> omega

theorem no_common_shift (n m c u v : ℕ) (hn : n%4=0) (hm : m%4=2)
    (h1 : n=c+u^2) (h2 : m=c+v^2) : False := by
  have E1 := congrArg (fun x : ℕ => x%4) h1
  have E2 := congrArg (fun x : ℕ => x%4) h2
  change n%4 = (c+u^2)%4 at E1
  change m%4 = (c+v^2)%4 at E2
  rw [hn,Nat.add_mod c] at E1
  rw [hm,Nat.add_mod c] at E2
  rcases square_mod_four u with hu|hu <;> rcases square_mod_four v with hv|hv <;>
    rw [hu] at E1 <;> rw [hv] at E2 <;> omega

-- E05: uniqueness is a certificate forcing the owner to be retained.
def CoversTarget (A : Set ℕ) (n : ℕ) : Prop := ∃ c ∈ A, ∃ t : ℕ, n=c+t^2

def PrivateWitness (A : Set ℕ) (a n : ℕ) : Prop :=
  a ∈ A ∧ (∃ t : ℕ, n=a+t^2) ∧
  ∀ c ∈ A, ∀ t : ℕ, n=c+t^2 → c=a

theorem private_forces_retention {A B : Set ℕ} {a n : ℕ} (hBA : B ⊆ A)
    (hW : PrivateWitness A a n) (hCov : CoversTarget B n) : a ∈ B := by
  obtain ⟨c,hc,t,ht⟩ := hCov
  have he := hW.2.2 c (hBA hc) t ht
  rwa [← he]

theorem private_forces_repair {A D : Set ℕ} {a n : ℕ}
    (hW : PrivateWitness A a n) (hCov : CoversTarget ((A \ {a}) ∪ D) n) :
    CoversTarget D n := by
  obtain ⟨c,hc,t,ht⟩ := hCov
  rcases hc with h|h
  · have he := hW.2.2 c h.1 t ht
    exact False.elim (h.2 (by simpa [he]))
  · exact ⟨c,h,t,ht⟩

-- E06: factor-pair inversion, with positivity and order in the statement.
theorem factor_forward (n m c u v : ℤ) (hu : 0 ≤ u) (hv : u < v)
    (hn : n=c+u^2) (hm : m=c+v^2) :
    ∃ h l : ℤ, 0<h ∧ h≤l ∧ h*l=m-n ∧ l-h=2*u ∧ l+h=2*v := by
  refine ⟨v-u,v+u,by omega,by omega,?_,by ring,by ring⟩
  rw [hm,hn]; ring

theorem factor_reverse (n m h l u v : ℤ) (hu : 0≤u) (hv : u<v)
    (hprod : h*l=m-n) (h1 : l-h=2*u) (h2 : l+h=2*v) :
    ∃ c : ℤ, n=c+u^2 ∧ m=c+v^2 := by
  have H : h=v-u := by omega
  have L : l=v+u := by omega
  rw [H,L] at hprod
  refine ⟨n-u^2,by ring,?_⟩
  nlinarith only [hprod]

theorem factor_owner_injective (a c t u t' u' : ℤ)
    (h : a+t^2=c+u^2) (h' : a+t'^2=c+u'^2)
    (hne : a≠c) (hd : t-u=t'-u') : t=t' ∧ u=u' := by
  have h0 : t-u ≠ 0 := by
    intro H
    have E : t=u := by omega
    rw [E] at h
    exact hne (by omega)
  have E : (t-u)*(t+u) = (t-u)*(t'+u') := by
    calc
      _ = c-a := by nlinarith only [h]
      _ = (t'-u')*(t'+u') := by nlinarith only [h']
      _ = _ := by rw [← hd]
  have F : t+u=t'+u' := mul_left_cancel₀ h0 E
  exact ⟨by omega,by omega⟩

-- E07: integer dual certificate for weighted finite set cover.
theorem weighted_cover {ι κ : Type*} (W : Finset ι) (D : Finset κ)
    (hit : κ → ι → Prop) [∀ c n, Decidable (hit c n)] (p : ι → ℕ) (H : ℕ)
    (hCov : ∀ n ∈ W, ∃ c ∈ D, hit c n)
    (hCap : ∀ c ∈ D, (∑ n ∈ W, if hit c n then p n else 0) ≤ H) :
    (∑ n ∈ W, p n) ≤ D.card * H := by
  calc
    (∑ n ∈ W, p n) ≤ ∑ n ∈ W, ∑ c ∈ D, if hit c n then p n else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨c,hc,hh⟩ := hCov n hn
      calc
        p n = (if hit c n then p n else 0) := by simp [hh]
        _ ≤ ∑ b ∈ D, if hit b n then p n else 0 :=
          Finset.single_le_sum (f := fun b => if hit b n then p n else 0)
            (fun b hb => Nat.zero_le _) hc
    _ = ∑ c ∈ D, ∑ n ∈ W, if hit c n then p n else 0 := Finset.sum_comm
    _ ≤ ∑ c ∈ D, H := Finset.sum_le_sum hCap
    _ = D.card * H := by simp

-- E04.1: finite-set part of stability; apply to successive square translates.
theorem stability_intersection {α : Type*} [DecidableEq α]
    (Q U V Z : Finset α) (h1 : Q ⊆ U ∪ V) (h2 : Q ⊆ V ∪ Z) :
    Q.card ≤ V.card + (U ∩ Z).card := by
  have hs : Q ⊆ V ∪ (U ∩ Z) := by
    intro x hx
    have hU := Finset.mem_union.mp (h1 hx)
    have hZ := Finset.mem_union.mp (h2 hx)
    by_cases hV : x ∈ V
    · exact Finset.mem_union.mpr (Or.inl hV)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hU.resolve_right hV,hZ.resolve_left hV⟩))
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

#print axioms square_mod_four
#print axioms no_cross_family
#print axioms no_common_shift
#print axioms private_forces_retention
#print axioms private_forces_repair
#print axioms factor_forward
#print axioms factor_reverse
#print axioms factor_owner_injective
#print axioms weighted_cover
#print axioms stability_intersection
end ErdosT3
