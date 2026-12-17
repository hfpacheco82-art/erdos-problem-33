import ErdosOwnerConsequences

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def deletedBelow (s : ℝ) (A' : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun a => SquareResidual.A s a ∧ ¬ A' a)

noncomputable def deletedOwnerIndices (s : ℝ) (A' : ℕ → Prop) (k : ℕ) : Finset ℕ := by
  classical
  exact (range (SquareResidual.w s k)).filter (fun i => ¬ A' (ownerOffset s k i))

theorem deleted_owner_indices_bound (s : ℝ) (A' : ℕ → Prop) (k : ℕ) (ε : ℝ)
    (he : 0 ≤ ε)
    (hkeep : ∀ i < SquareResidual.w s k,
      ε*(SquareResidual.w s k:ℝ) ≤ i → (i:ℝ) ≤ (1-ε)*SquareResidual.w s k →
      A' (ownerOffset s k i)) :
    ((deletedOwnerIndices s A' k).card:ℝ) ≤ 2*ε*SquareResidual.w s k+2 := by
  classical
  let w := SquareResidual.w s k
  let g := fun j : ℕ => 0+(j:ℝ)*1
  let L := meshSlice w g 0 (ε*w)
  let U := meshSlice w g ((1-ε)*w) w
  have Hsub : deletedOwnerIndices s A' k ⊆ L ∪ U := by
    intro i hi
    have H : i < w ∧ ¬ A' (ownerOffset s k i) := by
      simpa only [deletedOwnerIndices,mem_filter,Finset.mem_range,w] using hi
    by_cases h : (i:ℝ) < ε*w
    · exact Finset.mem_union_left _ (mem_meshSlice.mpr ⟨H.1,by dsimp [g]; positivity,by simpa [g]⟩)
    · apply Finset.mem_union_right
      have hh : (1-ε)*(w:ℝ) < (i:ℝ) := lt_of_not_ge (fun hu => H.2 (hkeep i H.1 (le_of_not_gt h) hu))
      exact mem_meshSlice.mpr ⟨H.1,by simpa [g] using hh.le,
        by simpa [g] using (show (i:ℝ)<w by exact_mod_cast H.1)⟩
  have HL := affine_mesh_card_bound w 0 1 0 (ε*w) zero_lt_one (by positivity)
  have HU := affine_mesh_card_bound w 0 1 ((1-ε)*w) w zero_lt_one (by nlinarith [mul_nonneg he (Nat.cast_nonneg (α:=ℝ) w)])
  have H : ((deletedOwnerIndices s A' k).card:ℝ) ≤ (L.card:ℝ)+U.card := by
    exact_mod_cast (Finset.card_le_card Hsub).trans (Finset.card_union_le _ _)
  change (L.card:ℝ)*1 ≤ _ at HL
  change (U.card:ℝ)*1 ≤ _ at HU
  linarith only [H,HL,HU]

theorem deleted_below_cover_bound (s : ℝ) (A' : ℕ → Prop) (X K : ℕ)
    (hK : ∀ j, SquareResidual.b s j ≤ X/4 → j<K) :
    (deletedBelow s A' X).card ≤ 2+∑ j ∈ range K, (deletedOwnerIndices s A' j).card := by
  classical
  let seed : Finset ℕ := {1,2}
  let T := (range K).biUnion fun j => (deletedOwnerIndices s A' j).image (ownerOffset s j)
  have H : deletedBelow s A' X ⊆ seed ∪ T := by
    intro a ha
    obtain ⟨hX,hA,hn⟩ : a<X+1 ∧ SquareResidual.A s a ∧ ¬ A' a := by
      simpa only [deletedBelow,mem_filter,Finset.mem_range] using ha
    rcases hA with h|h|⟨j,hj⟩
    · exact Finset.mem_union_left _ (by simp [seed,h])
    · exact Finset.mem_union_left _ (by simp [seed,h])
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      change SquareResidual.lo s j+4*i < X+1 at hX
      unfold SquareResidual.lo at hX
      have Hj := hK j (by omega)
      exact Finset.mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr Hj,
        mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hn⟩,rfl⟩⟩)
  have HT : T.card ≤ ∑ j ∈ range K, (deletedOwnerIndices s A' j).card := by
    exact Finset.card_biUnion_le.trans (sum_le_sum (fun j hj => Finset.card_image_le))
  exact (Finset.card_le_card H).trans ((Finset.card_union_le _ _).trans
    (by simpa [seed] using Nat.add_le_add_left HT seed.card))

theorem sum_widths_coarse (s : ℝ) (hs : 4/3 ≤ s) (k : ℕ) :
    SquareResidual.sumw s k ≤ ((2*SquareResidual.coef s+4)*s/(s-1))*s^k := by
  let W := 2*SquareResidual.coef s+4
  have hW : 0 ≤ W := by dsimp [W]; linarith [SquareResidual.coef_pos s hs]
  have hs₁ : 0 < s-1 := by linarith
  unfold SquareResidual.sumw
  apply (sum_le_sum (fun j hj => owner_width_le_linear s hs j)).trans
  change (∑ j ∈ range (k+1), W*s^j) ≤ _
  rw [← mul_sum,geom_sum_eq (by linarith : s≠1),pow_succ]
  calc
    _ ≤ W*(s^k*s/(s-1)) := by gcongr <;> linarith
    _ = _ := by dsimp [W]; ring

/-- Deleting any positive asymptotic proportion of the construction
    is impossible if eventual coverage is preserved. -/
theorem deletion_density_zero (s : ℝ) (hs : 4/3 ≤ s)
    (A' : ℕ → Prop) (hsub : ∀ a, A' a → SquareResidual.A s a)
    (N : ℕ) (hcover : ∀ n ≥ N, ∃ a : ℕ, A' a ∧ ∃ t : ℕ, n=a+t^2) :
    Tendsto (fun X : ℕ => ((deletedBelow s A' X).card:ℝ)/Real.sqrt X) atTop (𝓝 0) := by
  classical
  have hs' : 1 < s := by linarith
  have hs₀ : 0 < s := by linarith
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let C := (2*SquareResidual.coef s+4)*s/(s-1)
  have hC : 0 < C := by
    have h₀ := SquareResidual.coef_pos s hs
    have h₁ : 0 < s-1 := by linarith
    dsimp [C]; positivity
  let ε := min (1/4) (δ/(16*C*s))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he₁ : ε < 1/2 := (min_le_left ..).trans_lt (by norm_num)
  have hsmall : 4*ε*C*s ≤ δ/4 := by
    have H := (le_div_iff₀ (show 0<16*C*s by positivity)).mp (min_le_right (1/4:ℝ) (δ/(16*C*s)))
    linarith only [H,show ε*(16*C*s)=4*(4*ε*C*s) by ring]
  obtain ⟨K₀,HK₀⟩ := eventually_atTop.mp (interior_owners_retained s hs A' hsub N hcover ε he he₁)
  let B := ∑ j ∈ range K₀, (SquareResidual.w s j:ℝ)
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => by positivity)
  have Hsum (k : ℕ) :
      ∑ j ∈ range (k+2), ((deletedOwnerIndices s A' j).card:ℝ) ≤
        B+2*ε*SquareResidual.sumw s (k+1)+2*((k:ℝ)+2) := by
    have HE (j : ℕ) : ((deletedOwnerIndices s A' j).card:ℝ) ≤
        (if j<K₀ then (SquareResidual.w s j:ℝ) else 0)+2*ε*SquareResidual.w s j+2 := by
      by_cases hj : j<K₀
      · rw [if_pos hj]
        have HH : ((deletedOwnerIndices s A' j).card:ℝ) ≤ SquareResidual.w s j := by
          exact_mod_cast (Finset.card_le_card (filter_subset _ (range (SquareResidual.w s j)))).trans_eq (card_range _)
        linarith [mul_nonneg (show 0≤2*ε by positivity) (Nat.cast_nonneg (α:=ℝ) (SquareResidual.w s j))]
      · rw [if_neg hj,zero_add]
        exact deleted_owner_indices_bound s A' j ε he.le (HK₀ j (by omega))
    have HS := sum_le_sum (s:=range (k+2)) (fun j hj => HE j)
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum,sum_const,card_range,nsmul_eq_mul] at HS
    have Hsub : (range (k+2)).filter (fun j => j<K₀) ⊆ range K₀ := by
      intro j hj
      exact mem_range.mpr (mem_filter.mp hj).2
    have HS₀ := sum_le_sum_of_subset_of_nonneg Hsub (fun _ _ _ => by positivity :
      ∀ j ∈ range K₀, j ∉ (range (k+2)).filter (fun j => j<K₀) → 0 ≤ (SquareResidual.w s j:ℝ))
    have Hs :
        ∑ j ∈ range (k+2), (SquareResidual.w s j:ℝ) = SquareResidual.sumw s (k+1) := rfl
    rw [Hs] at HS
    push_cast at HS
    linarith only [HS,HS₀]
  have Hrate : Tendsto (fun k : ℕ => 2*(2+B+2*((k:ℝ)+2))/s^k) atTop (𝓝 0) := by
    have H := (((SquareResidual.invscale s hs).const_mul (2*(6+B))).add
      ((SquareResidual.linear_scale_zero s hs).const_mul 4))
    simp only [zero_mul,mul_zero,add_zero] at H
    exact H.congr (fun k => by ring)
  obtain ⟨K,HK⟩ := eventually_atTop.mp ((tendsto_order.mp Hrate).2 (δ/2) (by positivity))
  filter_upwards [eventually_ge_atTop (4*SquareResidual.b s (K+2)+4)] with X hX
  let z := X/4
  have Hlarge : ∃ j : ℕ, z < SquareResidual.b s j := by
    have H := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hs' (by decide : 2 ≠ 0))
    obtain ⟨j,hj⟩ := (tendsto_atTop.mp H ((z:ℝ)+2)).exists
    have Hj := SquareResidual.high_b s j
    rw [← pow_mul,Nat.mul_comm,pow_mul] at hj
    refine ⟨j,?_⟩
    exact_mod_cast (show (z:ℝ) < SquareResidual.b s j by linarith)
  have Hpos : 0 < Nat.find Hlarge := by
    by_contra! h
    have HE : Nat.find Hlarge = 0 := Nat.eq_zero_of_le_zero h
    have Hj := Nat.find_spec Hlarge
    rw [HE] at Hj
    have hb0 : SquareResidual.b s 0 = 1 := by simp [SquareResidual.b]
    rw [hb0] at Hj
    dsimp [z] at Hj
    omega
  obtain ⟨k,hk₀⟩ : ∃ k, Nat.find Hlarge = k+1 := ⟨Nat.find Hlarge-1, by omega⟩
  have hlo : SquareResidual.b s k ≤ z := le_of_not_gt (Nat.find_min Hlarge (by omega))
  have Hb (i j : ℕ) (h : i ≤ j) : SquareResidual.b s i≤SquareResidual.b s j := by
    apply Nat.floor_mono
    have H := pow_le_pow_right₀ hs'.le h
    gcongr
  have hhi : z < SquareResidual.b s (k+2) :=
    (hk₀ ▸ Nat.find_spec Hlarge).trans_le (Hb _ _ (by omega))
  have hk : K ≤ k := by
    apply Nat.le_of_not_gt
    intro hbad
    have H := Hb (k+2) (K+2) (by omega)
    dsimp [z] at hhi
    omega
  have Hk : ∀ j, SquareResidual.b s j ≤ X/4 → j<k+2 := by
    intro j hj
    apply Nat.lt_of_not_ge
    intro hbad
    have H := Hb (k+2) j hbad
    dsimp [z] at hhi
    omega
  have Hraw := deleted_below_cover_bound s A' X (k+2) Hk
  have Hr : ((deletedBelow s A' X).card:ℝ) ≤ 2+∑ j∈range (k+2), ((deletedOwnerIndices s A' j).card:ℝ) := by
    exact_mod_cast Hraw
  have Hmain := sum_widths_coarse s hs (k+1)
  change SquareResidual.sumw s (k+1) ≤ C*s^(k+1) at Hmain
  have HX : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hX' : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have hR : 0 < s^k := pow_pos hs₀ _
  have HE : s^k ≤ 2*Real.sqrt X := by
    have HB := SquareResidual.high_b s k
    have H : 4*SquareResidual.b s k ≤ X := by dsimp [z] at hlo; omega
    have H' : (4:ℝ)*SquareResidual.b s k ≤ X := by exact_mod_cast H
    have Hsq : (s^k)^2 ≤ (2*Real.sqrt X)^2 := by
      have HS := Real.sq_sqrt (Nat.cast_nonneg X)
      nlinarith only [HB,H',HX,HS]
    exact le_of_sq_le_sq Hsq (by positivity)
  have Hratio : s^k/Real.sqrt X ≤ 2 := (div_le_iff₀ hX').2 (by simpa [mul_comm] using HE)
  have Hsum' : _ ≤ B+2*ε*(C*s^(k+1))+2*((k:ℝ)+2) :=
    (Hsum k).trans (by
      linarith only [mul_le_mul_of_nonneg_left Hmain (show 0 ≤ 2*ε by positivity)])
  have HF := div_le_div_of_nonneg_right (Hr.trans (add_le_add_left Hsum' 2)) hX'.le
  have Ho : (2+B+2*((k:ℝ)+2))/Real.sqrt X < δ/2 := by
    have HR : (2+B+2*((k:ℝ)+2))/Real.sqrt X =
        ((2+B+2*((k:ℝ)+2))/s^k)*(s^k/Real.sqrt X) := by
      field_simp [hR.ne',hX'.ne']
    rw [HR]
    exact (mul_le_mul_of_nonneg_left Hratio (by positivity)).trans_lt (by
      have H := HK k hk; simpa [mul_comm,div_eq_mul_inv,mul_assoc,mul_left_comm] using H)
  have HW : (2*ε*(C*s^(k+1)))/Real.sqrt X ≤ δ/4 := by
    rw [pow_succ]
    have HH : 2*ε*(C*(s^k*s))/Real.sqrt X = (2*ε*C*s)*(s^k/Real.sqrt X) := by ring
    rw [HH]
    calc
      _ ≤ (2*ε*C*s)*2 := mul_le_mul_of_nonneg_left Hratio (by positivity)
      _ = 4*ε*C*s := by ring
      _ ≤ δ/4 := hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by positivity) hX'.le)]
  linarith only [HF,Ho,HW,hδ,
    show (2+(B+2*ε*(C*s^(k+1))+2*((k:ℝ)+2)))/Real.sqrt X =
      (2+B+2*((k:ℝ)+2))/Real.sqrt X+(2*ε*(C*s^(k+1)))/Real.sqrt X by ring]

end ErdosT3
