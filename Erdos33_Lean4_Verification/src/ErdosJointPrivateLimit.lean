import ErdosJointPrivateTransfer

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem deleted_indices_central_boundary (s : ℝ) (P : ℕ → Prop) (k : ℕ) (ε : ℝ)
    (he : 0 ≤ ε) :
    ((deletedOwnerIndices s P k).card:ℝ) ≤
      (deletedCentral s P ε k).card+2*ε*SquareResidual.w s k+2 := by
  classical
  let w := SquareResidual.w s k
  let g := fun j : ℕ => 0+(j:ℝ)*1
  let L := meshSlice w g 0 (ε*w)
  let U := meshSlice w g ((1-ε)*w) w
  have Hsub : deletedOwnerIndices s P k ⊆ deletedCentral s P ε k ∪ (L ∪ U) := by
    intro i hi
    have H : i < w := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    by_cases h : (i:ℝ) < ε*w
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_meshSlice.mpr
        ⟨H,by dsimp [g]; positivity,by simpa [g]⟩))
    · by_cases hh : (i:ℝ) ≤ (1-ε)*w
      · exact Finset.mem_union_left _ (mem_filter.mpr ⟨hi,le_of_not_gt h,hh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_meshSlice.mpr
          ⟨H,by simpa [g] using (le_of_not_ge hh),
            by simpa [g] using (show (i:ℝ)<w by exact_mod_cast H)⟩))
  have HL := affine_mesh_card_bound w 0 1 0 (ε*w) zero_lt_one (by positivity)
  have HU := affine_mesh_card_bound w 0 1 ((1-ε)*w) w zero_lt_one (by nlinarith [mul_nonneg he (Nat.cast_nonneg (α:=ℝ) w)])
  have H : ((deletedOwnerIndices s P k).card:ℝ) ≤
      (deletedCentral s P ε k).card+(L.card:ℝ)+U.card := by
    have HT := (Finset.card_le_card Hsub).trans (Finset.card_union_le _ _)
    have HU' := Finset.card_union_le L U
    exact_mod_cast (show (deletedOwnerIndices s P k).card ≤ (deletedCentral s P ε k).card + L.card + U.card by omega)
  change (L.card:ℝ)*1 ≤ _ at HL
  change (U.card:ℝ)*1 ≤ _ at HU
  linarith only [H,HL,HU]

theorem robustness_under_sparse_additions (s : ℝ) (hs : 4/3 ≤ s)
    (P : ℕ → Prop) (N : ℕ) (hcover : ∀ n ≥ N, ∃ d : ℕ, P d ∧ ∃ u : ℕ, n=d+u^2)
    (hextras : Tendsto (fun k : ℕ =>
      ((extrasBelow s P (witnessHorizon s k)).card:ℝ)/s^k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ((deletedOwnerIndices s P k).card:ℝ)/s^k) atTop (𝓝 0) := by
  let W := 2*SquareResidual.coef s+4
  have hW : 0 < W := by dsimp [W]; linarith [SquareResidual.coef_pos s hs]
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := min (1/4) (δ/(8*W))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he₁ : ε < 1/2 := (min_le_left ..).trans_lt (by norm_num)
  obtain ⟨C,hC,H⟩ := deleted_central_needs_extras s hs P N hcover ε he he₁
  have HE : Tendsto (fun k : ℕ => C*(((extrasBelow s P (witnessHorizon s k)).card:ℝ)/s^k)+2*(1/s^k))
      atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hextras.const_mul C).add ((SquareResidual.invscale s hs).const_mul 2)
  have Hε : 2*ε*W ≤ δ/4 := by
    have HD := (le_div_iff₀ (show 0 < 8*W by positivity)).mp
      (min_le_right (1/4:ℝ) (δ/(8*W)))
    linarith only [HD,show ε*(8*W)=4*(2*ε*W) by ring]
  filter_upwards [H,(tendsto_order.mp HE).2 (δ/2) (by positivity)] with k hk heK
  have hR : 0 < s^k := pow_pos (by linarith : 0 < s) _
  have HW : (SquareResidual.w s k:ℝ) ≤ W*s^k := owner_width_le_linear s hs k
  have Hdel := deleted_indices_central_boundary s P k ε he.le
  have Hsc : ((deletedOwnerIndices s P k).card:ℝ)/s^k ≤
      C*(((extrasBelow s P (witnessHorizon s k)).card:ℝ)/s^k)+2*(1/s^k)+2*ε*W := by
    apply (div_le_iff₀ hR).2
    have HF : ((C*(((extrasBelow s P (witnessHorizon s k)).card:ℝ)/s^k)+
        2*(1/s^k)+2*ε*W)*s^k) =
        C*((extrasBelow s P (witnessHorizon s k)).card:ℝ)+2+2*ε*(W*s^k) := by
      field_simp [hR.ne']; ring
    rw [HF]
    linarith only [Hdel,hk,mul_le_mul_of_nonneg_left HW (show 0 ≤ 2*ε by positivity)]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by positivity) hR.le)]
  linarith only [Hsc,heK,Hε,hδ]

end ErdosT3
