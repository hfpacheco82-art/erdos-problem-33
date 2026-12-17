import ErdosSparseLedger

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def variableBlock (s : ℝ) (w : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (range (w j)).image (ownerOffset s j)

noncomputable def variableSet (s : ℝ) (w : ℕ → ℕ) (seed : Finset ℕ) (n : ℕ) : Prop :=
  n ∈ seed ∨ ∃ j, n ∈ variableBlock s w j

theorem origin_mono (s : ℝ) (hs : 1 ≤ s) : Monotone (SquareResidual.b s) := by
  intro i j h
  apply Nat.floor_mono
  have H := pow_le_pow_right₀ hs h
  gcongr

theorem extra_width_count (s : ℝ) (hs : 4/3 ≤ s) (w : ℕ → ℕ) (seed : Finset ℕ) (k : ℕ) :
    (extrasBelow s (variableSet s w seed) (witnessHorizon s k)).card ≤
      seed.card+∑ j ∈ range (k+4), (w j-SquareResidual.w s j) := by
  classical
  let T := fun j => (Finset.Ico (SquareResidual.w s j) (w j)).image (ownerOffset s j)
  let I := range (k+4)
  have HI : extrasBelow s (variableSet s w seed) (witnessHorizon s k) ⊆ seed ∪ I.biUnion T := by
    intro n hn
    obtain ⟨hb,ha,hA⟩ : n < witnessHorizon s k+1 ∧ variableSet s w seed n ∧ ¬ SquareResidual.A s n := by
      simpa only [extrasBelow,mem_filter,Finset.mem_range] using hn
    rcases ha with ha|⟨j,hj⟩
    · exact Finset.mem_union_left _ ha
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      have hw : w j > i := Finset.mem_range.mp hi
      have hi' : SquareResidual.w s j ≤ i := le_of_not_gt (fun h => hA
        (Or.inr (Or.inr ⟨j,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,rfl⟩⟩)))
      have HJ : j < k+4 := by
        apply Nat.lt_of_not_ge
        intro hbad
        have G := origin_mono s (by linarith) hbad
        have J := SquareResidual.b_jump s hs (k+2)
        rw [show k+2+2=k+4 by omega] at J
        dsimp [witnessHorizon,ownerOffset,SquareResidual.lo] at hb
        omega
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,Finset.mem_range.mpr HJ,Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨hi',hw⟩,rfl⟩⟩)
  have HB : (I.biUnion T).card ≤ ∑ j ∈ I, (w j-SquareResidual.w s j) := by
    exact Finset.card_biUnion_le.trans (sum_le_sum (fun j _ =>
      Finset.card_image_le.trans_eq (Nat.card_Ico ..)))
  exact (Finset.card_le_card HI).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left HB _))

theorem variable_extras_sparse (s : ℝ) (hs : 4/3 ≤ s) (w : ℕ → ℕ) (seed : Finset ℕ)
    (Hplus : Tendsto (fun j : ℕ => ((w j-SquareResidual.w s j:ℕ):ℝ)/s^j) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ((extrasBelow s (variableSet s w seed) (witnessHorizon s k)).card:ℝ)/s^k)
      atTop (𝓝 0) := by
  have H := geometric_small_ledger s hs (fun j => ((w j-SquareResidual.w s j:ℕ):ℝ))
    (fun _ => by positivity) Hplus 4
  have H₀ := (SquareResidual.invscale s hs).const_mul (seed.card:ℝ)
  have HE : Tendsto (fun k : ℕ => (seed.card:ℝ)*(1/s^k)+
        (∑ j ∈ range (k+4), ((w j-SquareResidual.w s j:ℕ):ℝ))/s^k) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using H₀.add H
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) HE
  rw [← div_eq_mul_one_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast extra_width_count s hs w seed k)
    (pow_nonneg (by linarith) _)

theorem variable_block_separates (s : ℝ) (hs : 4/3 ≤ s) (w : ℕ → ℕ)
    (Hplus : Tendsto (fun j : ℕ => ((w j-SquareResidual.w s j:ℕ):ℝ)/s^j) atTop (𝓝 0)) :
    ∀ᶠ j : ℕ in atTop, SquareResidual.lo s j+4*w j < SquareResidual.lo s (j+1) := by
  have hs₁ : 1 < s := by linarith
  have hs₀ : 0 < s := by linarith
  let G := 2*SquareResidual.coef s+5
  let c := s^2-1
  have hc : 0 < c := by dsimp [c]; nlinarith
  have hG : 0 < G := by dsimp [G]; linarith [SquareResidual.coef_pos s hs]
  have HT := tendsto_pow_atTop_atTop_of_one_lt hs₁
  filter_upwards [(tendsto_order.mp Hplus).2 1 zero_lt_one,
    tendsto_atTop.mp HT ((G+3)/c)] with j hj hR
  have hR₀ : 0 < s^j := pow_pos hs₀ _
  have hR₁ : (1:ℝ) ≤ s^j := one_le_pow₀ hs₁.le
  have HB := (div_lt_iff₀ hR₀).mp hj
  have HNat : w j ≤ SquareResidual.w s j + (w j-SquareResidual.w s j) := by omega
  have HReal : (w j:ℝ) ≤ SquareResidual.w s j+((w j-SquareResidual.w s j:ℕ):ℝ) := by exact_mod_cast HNat
  have HW : (w j:ℝ) ≤ G*s^j := by
    have H := owner_width_le_linear s hs j
    dsimp [G]
    linarith only [HReal,HB,H]
  have HE := (div_le_iff₀ hc).mp hR
  have HS := mul_le_mul_of_nonneg_right HE hR₀.le
  have Hlo := (abs_le.mp (SquareResidual.lo_error s j)).2
  have Hhi := (abs_le.mp (SquareResidual.lo_error s (j+1))).1
  rw [show (s^(j+1))^2 = (s^j)^2*s^2 by rw [pow_succ s j]; ring] at Hhi
  dsimp [c] at HS
  have Hgap : (SquareResidual.lo s j:ℝ)+4*w j < SquareResidual.lo s (j+1) := by
    nlinarith only [Hlo,Hhi,HW,HS,hR₁]
  exact_mod_cast Hgap

theorem variable_missing_width_count (s : ℝ) (hs : 4/3 ≤ s) (w : ℕ → ℕ) (seed : Finset ℕ)
    (Hplus : Tendsto (fun j : ℕ => ((w j-SquareResidual.w s j:ℕ):ℝ)/s^j) atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop, SquareResidual.w s k-w k ≤
      (deletedOwnerIndices s (variableSet s w seed) k).card := by
  classical
  obtain ⟨K,HK⟩ := eventually_atTop.mp ((variable_block_separates s hs w Hplus).and (SquareResidual.separated s hs))
  let C := (seed ∪ (range K).biUnion (variableBlock s w)).sup id
  filter_upwards [eventually_ge_atTop K,(tendsto_atTop.mp (SquareResidual.lo_infty s hs) (C+1))] with k hk hc
  have Horder {i j : ℕ} : K ≤ i → i < j → SquareResidual.hi s i < SquareResidual.lo s j := SquareResidual.order_tail s K (fun j hj => (HK j hj).2)
  have HI : Finset.Ico (w k) (SquareResidual.w s k) ⊆ deletedOwnerIndices s (variableSet s w seed) k := by
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
    refine mem_filter.mpr ⟨Finset.mem_range.mpr hi₁,?_⟩
    intro ha
    have Hlo : C < ownerOffset s k i := by unfold ownerOffset; omega
    rcases ha with ha|⟨j,hj⟩
    · exact (not_le_of_gt Hlo) (Finset.le_sup (f:=id) (Finset.mem_union_left _ ha))
    · by_cases hJ : j < K
      · exact (not_le_of_gt Hlo) (Finset.le_sup (f:=id)
          (Finset.mem_union_right _ (mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hJ,hj⟩)))
      obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hj
      have ht' : t < w j := Finset.mem_range.mp ht
      rcases lt_trichotomy j k with H|rfl|H
      · have Hnext : SquareResidual.lo s (j+1) ≤ SquareResidual.lo s k := by
          by_cases hjk : j+1=k
          · simp [hjk]
          · exact (SquareResidual.lo_le_hi s (j+1)).trans
              (Horder (show K ≤ j+1 by omega) (show j+1<k by omega)).le
        have Hsep := (HK j (Nat.le_of_not_gt hJ)).1
        unfold ownerOffset at he
        omega
      · unfold ownerOffset at he
        omega
      · have Hsep := Horder hk H
        have Hhi : ownerOffset s k i ≤ SquareResidual.hi s k :=
          (SquareResidual.block_bounds s k _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi₁,rfl⟩)).2
        unfold ownerOffset at he Hhi
        omega
  have HH := Finset.card_le_card HI
  rwa [Nat.card_Ico] at HH

theorem fixed_origins_width_rigidity (s : ℝ) (hs : 4/3 ≤ s)
    (w : ℕ → ℕ) (seed : Finset ℕ)
    (Hplus : Tendsto (fun j : ℕ => ((w j-SquareResidual.w s j:ℕ):ℝ)/s^j) atTop (𝓝 0))
    (N : ℕ) (hcover : ∀ n ≥ N, ∃ d : ℕ, variableSet s w seed d ∧ ∃ u : ℕ, n=d+u^2) :
    Tendsto (fun k : ℕ => ((w k:ℝ)-(SquareResidual.w s k:ℝ))/s^k) atTop (𝓝 0) := by
  have HD := robustness_under_sparse_additions s hs (variableSet s w seed) N hcover
    (variable_extras_sparse s hs w seed Hplus)
  have Hminus : Tendsto (fun k : ℕ => ((SquareResidual.w s k-w k:ℕ):ℝ)/s^k) atTop (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun k => by positivity)) ?_ HD
    filter_upwards [variable_missing_width_count s hs w seed Hplus] with k hk
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (pow_nonneg (by linarith) _)
  have H := Hplus.sub Hminus
  simp only [sub_zero] at H
  refine H.congr (fun k => ?_)
  rw [← sub_div]
  congr 1
  by_cases hk : w k ≤ SquareResidual.w s k
  · rw [Nat.sub_eq_zero_of_le hk,Nat.cast_zero,Nat.cast_sub hk]; ring
  · have Hk := Nat.le_of_not_ge hk
    rw [Nat.sub_eq_zero_of_le Hk,Nat.cast_zero,Nat.cast_sub Hk]; ring

end ErdosT3
