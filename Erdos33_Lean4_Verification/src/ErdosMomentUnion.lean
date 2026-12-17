import ErdosMomentBlockError

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def residualMoment (s : ℝ) (X : ℕ) : ℝ :=
  ∑ a ∈ SquareResidual.countSet s X, (truncRoots X a:ℝ)

theorem weight_union_le (A B : Finset ℕ) (f : ℕ → ℝ) (h : ∀ a, 0 ≤ f a) :
    ∑ a ∈ A ∪ B, f a ≤ (∑ a ∈ A, f a)+(∑ a ∈ B, f a) := by
  classical
  have H := Finset.sum_union_inter (s₁:=A) (s₂:=B) (f:=f)
  have J : 0 ≤ ∑ a ∈ A ∩ B, f a := sum_nonneg (fun a _ => h a)
  linarith only [H,J]

theorem finite_weight_biunion_le (I : Finset ℕ) (B : ℕ → Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ a, 0 ≤ f a) :
    ∑ a ∈ I.biUnion B, f a ≤ ∑ j ∈ I, ∑ a ∈ B j, f a := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hj]
    exact (weight_union_le _ _ _ h).trans (add_le_add_left ih _)

/-- Finite prefix and overlaps do not change the first-moment scale.
    This proof handles exact cuts, not an idealized disjoint union. -/
theorem moment_union_ledger_error (s : ℝ) (K k X : ℕ) (hk : K ≤ k+1)
    (Hsep : ∀ j ≥ K, SquareResidual.hi s j < SquareResidual.lo s (j+1))
    (hX : X < SquareResidual.lo s (k+2)) :
    |residualMoment s X-∑ j ∈ range (k+2), blockSqrtMoment s X j| ≤
      SquareResidual.count s X+(2+SquareResidual.sumw s K)*Real.sqrt X := by
  classical
  let f := fun a : ℕ => Real.sqrt ((X:ℝ)-(a:ℝ))
  have hf (a : ℕ) : 0 ≤ f a := Real.sqrt_nonneg _
  have hfU (a : ℕ) : f a ≤ Real.sqrt X := Real.sqrt_le_sqrt (sub_le_self _ (by positivity))
  let I := Finset.Ico K (k+2)
  let T := I.biUnion (SquareResidual.block s)
  let S := (range K).biUnion (SquareResidual.block s)
  let P := ({1,2}:Finset ℕ) ∪ S
  let A := SquareResidual.countSet s X
  have hsub : A ⊆ P ∪ T := by
    intro a ha
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp ha
    have HN := Finset.mem_range.mp hb
    rcases ha with h|h|⟨j,hj⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h]))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h]))
    · by_cases H : j<K
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ 
          (mem_biUnion.mpr ⟨j,mem_range.mpr H,hj⟩))
      · apply Finset.mem_union_right
        have hA := (SquareResidual.block_bounds s j a hj).1
        have hJ : j < k+2 := by
          apply Nat.lt_of_not_ge
          intro Hbad
          by_cases h : j=k+2
          · rw [h] at hA; omega
          · have HH := SquareResidual.order_tail s K Hsep
                (show K ≤ k+2 by omega) (show k+2 < j by omega)
            have Hs := SquareResidual.lo_le_hi s (k+2)
            omega
        exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨Nat.le_of_not_gt H,hJ⟩,hj⟩
  have hincl : T.filter (· ≤ X) ⊆ A := by
    intro a ha
    obtain ⟨ha,hX⟩ := Finset.mem_filter.mp ha
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inr (Or.inr ⟨j,ha⟩)⟩
  have HTlower : ∑ a ∈ T, f a ≤ ∑ a ∈ A, f a := by
    have HE : ∑ a ∈ T, f a = ∑ a ∈ T.filter (· ≤ X), f a := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro a ha hb
      have hh : ¬ a≤X := fun h => hb (mem_filter.mpr ⟨ha,h⟩)
      exact Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (Nat.le_of_not_ge hh)))
    rw [HE]
    exact sum_le_sum_of_subset_of_nonneg hincl (fun a _ _ => hf a)
  have HTupper : ∑ a ∈ A, f a ≤ (∑ a ∈ T, f a)+(∑ a ∈ P, f a) := by
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hf a)).trans
      ((weight_union_le P T f hf).trans_eq (add_comm _ _))
  have HTdisj : (I : Set ℕ).PairwiseDisjoint (SquareResidual.block s) := by
    intro i hi j hj hij
    change i ∈ I at hi
    change j ∈ I at hj
    have hi₀ := (Finset.mem_Ico.mp hi).1
    have hj₀ := (Finset.mem_Ico.mp hj).1
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have HA := SquareResidual.block_bounds s i a ha
    have HB := SquareResidual.block_bounds s j a hb
    rcases lt_or_gt_of_ne hij with h|h
    · have := SquareResidual.order_tail s K Hsep hi₀ h
      omega
    · have := SquareResidual.order_tail s K Hsep hj₀ h
      omega
  have HT : ∑ a ∈ T, f a = ∑ j ∈ I, blockSqrtMoment s X j :=
    Finset.sum_biUnion HTdisj
  have HP : ∑ a ∈ P, f a ≤ 2*Real.sqrt X+∑ j ∈ range K, blockSqrtMoment s X j := by
    have H := (weight_union_le ({1,2}:Finset ℕ) S f hf).trans (add_le_add
      (sum_le_sum (s:=({1,2}:Finset ℕ)) (fun a _ => hfU a))
      (finite_weight_biunion_le (range K) (SquareResidual.block s) f hf))
    simpa [P,nsmul_eq_mul,blockSqrtMoment,f] using H
  have Haux : ∑ j ∈ range K, blockSqrtMoment s X j ≤ SquareResidual.sumw s K*Real.sqrt X := by
    have HB : ∑ j ∈ range K, blockSqrtMoment s X j ≤
        ∑ j ∈ range K, (SquareResidual.w s j:ℝ)*Real.sqrt X := by
      apply Finset.sum_le_sum
      intro j hj
      unfold blockSqrtMoment
      simpa [SquareResidual.block_card,nsmul_eq_mul] using
        (Finset.sum_le_sum (s:=SquareResidual.block s j) (fun a _ => hfU a))
    rw [← sum_mul] at HB
    unfold SquareResidual.sumw
    apply HB.trans
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ K)) (fun _ _ _ => by positivity)) (by positivity)
  have HL := Finset.sum_range_add_sum_Ico (blockSqrtMoment s X) (show K≤k+2 by omega)
  have He := physical_moment_sqrt_error A X
  have Hr : (A.filter (· ≤ X)).card ≤ A.card := Finset.card_le_card (filter_subset _ _)
  have Hcr : ((A.filter (· ≤ X)).card:ℝ) ≤ SquareResidual.count s X := by unfold SquareResidual.count; exact_mod_cast Hr
  change 0 ≤ residualMoment s X - (∑ a ∈ A, f a) ∧
    residualMoment s X - (∑ a ∈ A, f a) ≤ ((A.filter (· ≤ X)).card:ℝ) at He
  change _ + (∑ j ∈ I, blockSqrtMoment s X j) = _ at HL
  rw [HT] at HTlower HTupper
  let Tsum := ∑ j ∈ I, blockSqrtMoment s X j
  let Usum := ∑ j ∈ range K, blockSqrtMoment s X j
  let Psum := ∑ a ∈ P, f a
  let Asum := ∑ a ∈ A, f a
  change Tsum ≤ Asum at HTlower
  change Asum ≤ Tsum+Psum at HTupper
  change Psum ≤ 2*Real.sqrt X+Usum at HP
  change Usum ≤ SquareResidual.sumw s K*Real.sqrt X at Haux
  have HL' : Usum+Tsum=∑ j ∈ range (k+2), blockSqrtMoment s X j := HL
  change 0 ≤ residualMoment s X-Asum ∧ residualMoment s X-Asum ≤ ((A.filter (· ≤ X)).card:ℝ) at He
  rw [← HL',add_mul]
  have HC : 0 ≤ SquareResidual.count s X := by unfold SquareResidual.count; positivity
  apply abs_le.mpr
  constructor
  · linarith only [HTlower,Haux,He.1,HC,Real.sqrt_nonneg (X:ℝ)]
  · have H₁ : residualMoment s X-Asum ≤ SquareResidual.count s X := He.2.trans Hcr
    have H₂ : Asum-(Usum+Tsum) ≤ 2*Real.sqrt X := by
      apply (sub_le_iff_le_add).2
      exact HTupper.trans ((add_le_add_left HP Tsum).trans_eq (by ring))
    calc
      _ = (residualMoment s X-Asum)+(Asum-(Usum+Tsum)) := by ring
      _ ≤ SquareResidual.count s X + 2*Real.sqrt X := add_le_add H₁ H₂
      _ ≤ _ := add_le_add_left (le_add_of_nonneg_right (show 0 ≤ SquareResidual.sumw s K*Real.sqrt X by unfold SquareResidual.sumw; positivity)) _

end ErdosT3
