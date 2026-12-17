import SquareLimits

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

structure OrderedBlocks where
  B : ℕ → Finset ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  seed : Finset ℕ
  lo_le_hi : ∀ i, lo i ≤ hi i
  bounds : ∀ i n, n ∈ B i → lo i ≤ n ∧ n ≤ hi i
  lo_infty : Tendsto lo atTop atTop
  sep : ∀ᶠ i in atTop, hi i < lo (i+1)

namespace OrderedBlocks

variable (b : OrderedBlocks)

noncomputable def trunc (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun n => n ∈ b.seed ∨ ∃ i, n ∈ b.B i)

noncomputable def value (X : ℕ) : ℝ := (b.trunc X).card
noncomputable def ratio (X : ℕ) : ℝ := b.value X / Real.sqrt X
noncomputable def ledger (k : ℕ) : ℝ := ∑ i ∈ range (k+1), ((b.B i).card:ℝ)

theorem tail_order (K : ℕ) (H : ∀ i ≥ K, b.hi i < b.lo (i+1))
    {i j : ℕ} (hi : K ≤ i) (hij : i < j) : b.hi i < b.lo j := by
  have hm : Monotone (fun k : ℕ => b.lo (K+k)) := by
    apply monotone_nat_of_le_succ
    intro k
    simpa [Nat.add_assoc] using (b.lo_le_hi (K+k)).trans (H _ (by omega)).le
  have h := hm (show i+1-K≤ j-K by omega)
  simp only [show K+(i+1-K)=i+1 by omega,show K+(j-K)=j by omega] at h
  exact (H i hi).trans_le h

theorem locate (K X : ℕ) (H : b.lo K ≤ X) :
    ∃ k ≥ K, b.lo k ≤ X ∧ X < b.lo (k+1) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (tendsto_atTop.mp b.lo_infty (X+1))
  have E : ∃ j, X < b.lo (K+j) := ⟨U, by have := hU (K+U) (by omega); omega⟩
  let j := Nat.find E
  have hj : X < b.lo (K+j) := Nat.find_spec E
  have hj₁ : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,add_zero] at hj
    omega
  have hmin := Nat.find_min E (show j-1 < j by omega)
  refine ⟨K+(j-1),by omega,Nat.le_of_not_gt hmin,?_⟩
  rwa [show K+(j-1)+1=K+j by omega]

theorem value_upper (K k X : ℕ) (hk : K ≤ k)
    (H : ∀ i ≥ K, b.hi i < b.lo (i+1)) (hX : X < b.lo (k+1)) :
    b.value X ≤ (b.seed.card:ℝ)+b.ledger k := by
  classical
  let I := range (k+1)
  have HT : b.trunc X ⊆ b.seed ∪ I.biUnion b.B := by
    intro n hn
    obtain ⟨hn,ha⟩ := Finset.mem_filter.mp hn
    rcases ha with ha|⟨j,hj⟩
    · exact Finset.mem_union_left _ ha
    · have hJ : j < k+1 := by
        apply Nat.lt_of_not_ge
        intro hbad
        have hN := Finset.mem_range.mp hn
        have hL := (b.bounds j n hj).1
        by_cases h : j=k+1
        · rw [h] at hL; omega
        · have hh := b.tail_order K H (show K ≤ k+1 by omega) (show k+1 < j by omega)
          have hhi := b.lo_le_hi (k+1)
          omega
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hJ,hj⟩)
  have H := (Finset.card_le_card HT).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))
  unfold value ledger
  exact_mod_cast H

theorem value_lower (K k : ℕ) (hk : K ≤ k)
    (H : ∀ i ≥ K, b.hi i < b.lo (i+1)) :
    b.ledger k-(∑ i ∈ range K, ((b.B i).card:ℝ)) ≤ b.value (b.hi k) := by
  classical
  let I := Finset.Ico K (k+1)
  have HD : (I : Set ℕ).PairwiseDisjoint b.B := by
    intro i hi j hj hij
    change i ∈ I at hi
    change j ∈ I at hj
    have hI := Finset.mem_Ico.mp hi
    have hJ := Finset.mem_Ico.mp hj
    change Disjoint (b.B i) (b.B j)
    rw [Finset.disjoint_left]
    intro n hni hnj
    have hNI := b.bounds i n hni
    have hNJ := b.bounds j n hnj
    rcases lt_or_gt_of_ne hij with h|h
    · have := b.tail_order K H hI.1 h
      omega
    · have := b.tail_order K H hJ.1 h
      omega
  have HT : I.biUnion b.B ⊆ b.trunc (b.hi k) := by
    intro n hn
    obtain ⟨i,hi,hni⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
    have hN := (b.bounds i n hni).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,Or.inr ⟨i,hni⟩⟩
    by_cases h : i=k
    · subst i; omega
    · have Hlt := b.tail_order K H hi₀ (show i < k by omega)
      have := b.lo_le_hi k
      omega
  have HC := Finset.card_le_card HT
  rw [Finset.card_biUnion HD] at HC
  have H₀ : (∑ i ∈ I, ((b.B i).card:ℝ)) ≤ b.value (b.hi k) := by
    unfold value
    exact_mod_cast HC
  have HE : (∑ i ∈ range K, ((b.B i).card:ℝ))+(∑ i ∈ I, ((b.B i).card:ℝ))=b.ledger k :=
    sum_range_add_sum_Ico _ (show K≤ k+1 by omega)
  linarith only [H₀,HE]

theorem fraction_const_vanish (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (a : ℝ) :
    Tendsto (fun k => a / Real.sqrt (v k)) atTop (𝓝 0) := by
  have H : Tendsto (fun j : ℕ => Real.sqrt (v j)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    by_cases h : x ≤ 0
    · exact Filter.Eventually.of_forall (fun _ => h.trans (Real.sqrt_nonneg _))
    · have HV := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hv
      filter_upwards [tendsto_atTop.mp HV (x^2)] with j hj
      exact (Real.le_sqrt (le_of_not_ge h) (by positivity)).2 hj
  simpa only [mul_zero,div_eq_mul_inv,Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp H).const_mul a

theorem double_infty (p : ℕ) : Tendsto (fun n : ℕ => 2*n+p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  exact (eventually_ge_atTop n).mono (fun k hk => by omega)

end OrderedBlocks
end ErdosT3
