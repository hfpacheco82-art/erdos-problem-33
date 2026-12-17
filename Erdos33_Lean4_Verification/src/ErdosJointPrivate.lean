import ErdosRemovalLimits

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem private_targets_disjoint (s : ℝ) (k : ℕ) {i j : ℕ}
    (hi : i < SquareResidual.w s k) (hj : j < SquareResidual.w s k)
    (hij : i ≠ j) (α β : ℝ) :
    Disjoint ((ownerPrivateRoots s k i α β).image (ownerWitnessTarget s k i))
      ((ownerPrivateRoots s k j α β).image (ownerWitnessTarget s k j)) := by
  classical
  rw [Finset.disjoint_left]
  intro n hn hm
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hn
  obtain ⟨u,hu,hf⟩ := Finset.mem_image.mp hm
  unfold ownerPrivateRoots at ht
  have H := (Finset.mem_filter.mp ht).2
  have ha : SquareResidual.A s (ownerOffset s k j) :=
    Or.inr (Or.inr ⟨k,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩⟩)
  have heq : ownerWitnessTarget s k i t = ownerOffset s k j+(2*u)^2 := he.trans hf.symm
  have HH := (H (ownerOffset s k j) ha (2*u) heq).1
  unfold ownerOffset at HH
  exact hij (by omega)

theorem private_target_root_injective (s : ℝ) (k i : ℕ) :
    Function.Injective (ownerWitnessTarget s k i) := by
  intro t u he
  rcases lt_trichotomy t u with h|h|h
  · have H := Nat.pow_lt_pow_left (show 2*t < 2*u by omega) (by decide : 2 ≠ 0)
    dsimp [ownerWitnessTarget] at he
    omega
  · exact h
  · have H := Nat.pow_lt_pow_left (show 2*u < 2*t by omega) (by decide : 2 ≠ 0)
    dsimp [ownerWitnessTarget] at he
    omega

/-- All the private targets for deleted owners are different across
    owners. New elements, rather than surviving original ones, must
    cover them. Each new element can cover at most sqrt(M)+1 of them. -/
theorem joint_private_finite_capacity (s : ℝ) (k M : ℕ) (I D : Finset ℕ)
    (α β : ℝ) (hI : ∀ i ∈ I, i < SquareResidual.w s k)
    (hD : ∀ i ∈ I, ∀ t ∈ ownerPrivateRoots s k i α β,
      ownerWitnessTarget s k i t ≤ M ∧
        ∃ d ∈ D, ∃ u : ℕ, ownerWitnessTarget s k i t=d+u^2) :
    (∑ i ∈ I, (ownerPrivateRoots s k i α β).card) ≤ D.card*(Nat.sqrt M+1) := by
  classical
  let wi := fun i => (ownerPrivateRoots s k i α β).image (ownerWitnessTarget s k i)
  let W := I.biUnion wi
  have HS : (I : Set ℕ).PairwiseDisjoint wi := by
    intro i hi j hj hij
    exact private_targets_disjoint s k (hI i hi) (hI j hj) hij α β
  have Hcard : W.card = ∑ i ∈ I, (ownerPrivateRoots s k i α β).card := by
    rw [Finset.card_biUnion HS]
    congr 1
    ext i
    exact Finset.card_image_of_injective _ (private_target_root_injective s k i)
  rw [← Hcard]
  have HW (n : ℕ) (hn : n ∈ W) :
      n ≤ M ∧ ∃ d ∈ D, ∃ u : ℕ, n=d+u^2 := by
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hm
    exact hD i hi t ht
  apply finite_capacity W D (fun d n => ∃ u : ℕ, n=d+u^2) _ (fun n hn => (HW n hn).2)
  intro d hd
  let V := (range (Nat.sqrt M+1)).image (fun u => d+u^2)
  have HV : W.filter (fun n => ∃ u : ℕ, n=d+u^2) ⊆ V := by
    intro n hn
    obtain ⟨hn,t,ht⟩ := Finset.mem_filter.mp hn
    have HN := (HW n hn).1
    have HT : t ≤ Nat.sqrt M := by
      rw [Nat.le_sqrt]
      rw [pow_two] at ht
      omega
    exact Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr (by omega),ht.symm⟩
  exact (Finset.card_le_card HV).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

end ErdosT3
