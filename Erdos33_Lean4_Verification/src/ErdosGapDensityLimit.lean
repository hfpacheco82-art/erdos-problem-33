import ErdosFiniteTargetDensity
import ErdosGapProfile
import ErdosNormalizedTargetTail

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

theorem limit_target_ramp_eq_gap_term (s : ℝ) (hs : 1 < s) (l : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    limitTargetRamp s l y = gapTerm ((s^2)⁻¹) l (Real.sqrt y) := by
  have Hq : (s^2)⁻¹*s^2 = 1 := inv_mul_cancel₀ (by positivity)
  rw [gapTerm_original s _ hs Hq,Real.sq_sqrt hy]
  unfold limitTargetRamp SquareResidual.coef pastOffset
  have E : (s^(2*(l+1)))⁻¹ = (s^2)⁻¹^(l+1) := by rw [pow_mul,← inv_pow]
  rw [E,← pow_mul]
  congr 2
  ring

theorem limit_target_ramp_le_one (s : ℝ) (hs : 1 < s) (l : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    limitTargetRamp s l y ≤ 1 := by
  let c := pastOffset s l
  let P := SquareResidual.coef s*(s^(2*(l+1)))⁻¹
  have hc : 0 < c := past_offset_positive s hs l
  have Hs : 1 < s^4 := one_lt_pow₀ hs (by decide)
  have hp : 0 ≤ P := by dsimp [P,SquareResidual.coef]; positivity
  have HE : P^2 = (s^4-1)*(s^(2*(l+1)))⁻¹^2 := by
    unfold P SquareResidual.coef
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr Hs.le)]
  have HP : P^2 ≤ c := by
    unfold c pastOffset
    rw [HE]
    have HH : s^4 ≤ (s^(2*(l+1)))^2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hs.le (by omega)
    have H := mul_le_mul_of_nonneg_right HH (sq_nonneg ((s^(2*(l+1)))⁻¹))
    have Hel : (s^(2*(l+1)))^2*(s^(2*(l+1)))⁻¹^2=1 := by
      rw [← mul_pow,mul_inv_cancel₀ (pow_ne_zero _ (by linarith : s ≠ 0)),one_pow]
    rw [Hel] at H
    linarith only [H]
  have hY : 0 < y+c := add_pos_of_nonneg_of_pos hy hc
  change P/Real.sqrt (y+c) ≤ 1
  apply (div_le_one (Real.sqrt_pos.mpr hY)).2
  have H : P ≤ Real.sqrt c := by
    have H := Real.sqrt_le_sqrt HP
    rwa [Real.sqrt_sq hp] at H
  exact H.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left hy))

theorem prefix_gap_integrals_limit (s : ℝ) (hs : 1 < s) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun J : ℕ => ∫ y in a..b, ∏ l : Fin J, max 0 (1-limitTargetRamp s l.val y)) atTop
      (𝓝 (∫ y in a..b, gapProfile ((s^2)⁻¹) (Real.sqrt y))) := by
  let q := (s^2)⁻¹
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hs (by decide))
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  obtain ⟨_,HCont,HUnif⟩ := gap_profile_analytic hq₀ hq₁ hsqa
  let f := fun y => gapProfile q (Real.sqrt y)
  let fJ := fun (J : ℕ) (y : ℝ) => ∏ l : Fin J, max 0 (1-limitTargetRamp s l.val y)
  have Hf : ContinuousOn f (Set.Icc a b) := HCont.comp Real.continuous_sqrt.continuousOn
    (fun y hy => Real.sqrt_le_sqrt hy.1)
  have HfJ (J : ℕ) : ContinuousOn (fJ J) (Set.Icc a b) := by
    unfold fJ
    apply continuousOn_finset_prod
    intro l hl
    exact continuous_max.comp_continuousOn (continuousOn_const.prodMk
      (continuousOn_const.sub (limit_target_ramp_continuous s hs l.val a b ha)))
  have HI : IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable (by
    rwa [uIcc_of_le hab.le])
  have HIJ (J : ℕ) : IntervalIntegrable (fJ J) volume a b := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hab.le]; exact HfJ J)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(b-a))
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) (sub_pos.mpr hab))
  rw [Metric.tendstoUniformlyOn_iff] at HUnif
  filter_upwards [HUnif δ hδ] with J HJ
  have hclose (y : ℝ) (hy : y ∈ Set.Icc a b) : |fJ J y-f y| ≤ δ := by
    have hy₀ : 0 ≤ y := ha.le.trans hy.1
    have E : fJ J y = ∏ l ∈ range J, (1-gapTerm q l (Real.sqrt y)) := by
      unfold fJ
      rw [← Fin.prod_univ_eq_prod_range]
      apply prod_congr rfl
      intro l hl
      rw [max_eq_right (sub_nonneg.mpr (limit_target_ramp_le_one s hs l hy₀)),
        limit_target_ramp_eq_gap_term s hs l hy₀]
    rw [E]
    have H := HJ (Real.sqrt y) (Real.sqrt_le_sqrt hy.1)
    rw [Real.dist_eq,abs_sub_comm] at H
    exact H.le
  let v := fun y => fJ J y-f y
  have hVI : IntervalIntegrable v volume a b := (HIJ J).sub HI
  have hVI' : IntervalIntegrable (fun y => |v y|) volume a b := hVI.abs
  have HC := (intervalIntegral.abs_integral_le_integral_abs (f:=v) hab.le).trans
    (intervalIntegral.integral_mono_on hab.le hVI' continuous_const.continuousOn.intervalIntegrable hclose)
  rw [intervalIntegral.integral_sub (HIJ J) HI, intervalIntegral.integral_const, smul_eq_mul] at HC
  rw [Real.dist_eq]
  have HE : (b-a)*δ = ε/2 := by dsimp [δ]; field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
  exact HC.trans_lt (by rw [HE]; linarith)


noncomputable def allPastTargetGapSet (s : ℝ) (k : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (naturalSamples ((s^k)^2) a b).filter (fun t =>
    ∀ l : ℕ, 2*(l+1) ≤ k → ¬ ∃ j : ℕ, j^2 ≤ oldTargetOrigin s k l t ∧
      oldTargetOrigin s k l t-j^2 < SquareResidual.w s (k-2*(l+1)))

theorem full_vs_prefix_target_gap_counts (s : ℝ) (hs : 1 < s) (k J : ℕ) (hk : 2*J ≤ k)
    (a b : ℝ) :
    (allPastTargetGapSet s k a b).card ≤ prefixGapCount (J:=J) s k a b ∧
      prefixGapCount (J:=J) s k a b ≤
        (allPastTargetGapSet s k a b).card+(targetTailHits s k (k-2*J) a b).card := by
  classical
  unfold prefixGapCount
  constructor
  · apply Finset.card_le_card
    intro t ht
    obtain ⟨ht',H⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht',fun l => H l.val (by omega)⟩
  · apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro t ht
    obtain ⟨ht',Ht⟩ := mem_filter.mp ht
    by_cases H : t ∈ allPastTargetGapSet s k a b
    · exact mem_union_left _ H
    · apply Finset.mem_union_right
      change ¬ t ∈ (naturalSamples ((s^k)^2) a b).filter _ at H
      simp only [mem_filter, ht',true_and] at H
      push_neg at H
      obtain ⟨l,hl,j,hj,hw⟩ := H
      have hJl : J ≤ l := by
        by_contra! h
        exact Ht ⟨l,h⟩ ⟨j,hj,hw⟩
      let i := k-2*(l+1)
      let f := oldTargetOrigin s k l t-j^2
      have hi : i ∈ range (k-2*J+1) := mem_range.mpr (by dsimp [i]; omega)
      have hf : f ∈ range (SquareResidual.w s i) := mem_range.mpr hw
      have HE (c : ℕ) : c ∈ pastOffsetSet s (k-2*J) ↔
          c ∈ (range (k-2*J+1)).biUnion fun i => (range (SquareResidual.w s i)).image (fun f => SquareResidual.b s i+f) := Iff.rfl
      have hc : SquareResidual.b s i+f ∈ pastOffsetSet s (k-2*J) :=
        (HE _).mpr (mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨f,hf,rfl⟩⟩)
      change t ∈ (naturalSamples ((s^k)^2) a b).filter _
      refine mem_filter.mpr ⟨ht',_,hc,j,?_⟩
      have Hbm : SquareResidual.b s i ≤ SquareResidual.b s k := by
        apply Nat.floor_mono
        have Hi : s^i ≤ s^k := pow_le_pow_right₀ hs.le (Nat.sub_le ..)
        gcongr
      have HE₀ : SquareResidual.b s i + oldTargetOrigin s k l t = t+SquareResidual.b s k := by
        change SquareResidual.b s i + (t+SquareResidual.b s k-SquareResidual.b s i) = _
        omega
      have HE₁ : j^2+f = oldTargetOrigin s k l t := Nat.add_sub_of_le hj
      change t+SquareResidual.b s k=SquareResidual.b s i+f+j^2
      omega

/-- Full limit for the same-family normalized target model, on positive
    windows. All preceding blocks of that family are included. The two
    original seed offsets, opposite-family exclusion and substitution
    capacity are separate obligations. -/
theorem all_past_target_gap_density (s : ℝ) (hs : 4/3 ≤ s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun k : ℕ => ((allPastTargetGapSet s k a b).card:ℝ)/(s^k)^2) atTop
      (𝓝 (∫ y in a..b, gapProfile ((s^2)⁻¹) (Real.sqrt y))) := by
  have hs' : 1 < s := by linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let I := ∫ y in a..b, gapProfile ((s^2)⁻¹) (Real.sqrt y)
  let IJ := fun J : ℕ => ∫ y in a..b, ∏ l : Fin J, max 0 (1-limitTargetRamp s l.val y)
  let C := ((2*SquareResidual.coef s+4)*s/(s-1))*(Real.sqrt (b+1)+2)
  have hC : Tendsto (fun J : ℕ => C*(s^(2*J))⁻¹) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hs' (by decide : 2 ≠ 0)))).const_mul C
    simpa only [← pow_mul,mul_zero] using H
  have HA := Metric.tendsto_nhds.mp (prefix_gap_integrals_limit s hs' ha hab) (ε/3) (by positivity)
  have HB := (tendsto_order.mp hC).2 (ε/3) (by positivity)
  obtain ⟨J,HJ,HK⟩ := (HA.and HB).exists
  have HT := Metric.tendsto_nhds.mp (prefix_target_gap_density (J:=J) s hs ha hab) (ε/3) (by positivity)
  filter_upwards [HT,eventually_ge_atTop (2*J)] with k ht hk
  let F := ((allPastTargetGapSet s k a b).card:ℝ)/(s^k)^2
  let P := (prefixGapCount (J:=J) s k a b:ℝ)/(s^k)^2
  have hp : F ≤ P ∧ P ≤ F+C*(s^(2*J))⁻¹ := by
    have HR : 0 ≤ (s^k)^2 := sq_nonneg _
    have H := full_vs_prefix_target_gap_counts s hs' k J hk a b
    have H₁ : ((allPastTargetGapSet s k a b).card:ℝ) ≤ prefixGapCount (J:=J) s k a b := by exact_mod_cast H.1
    have H₂ : (prefixGapCount (J:=J) s k a b:ℝ) ≤
        ((allPastTargetGapSet s k a b).card:ℝ)+(targetTailHits s k (k-2*J) a b).card := by exact_mod_cast H.2
    refine ⟨div_le_div_of_nonneg_right H₁ HR,?_⟩
    have HH := div_le_div_of_nonneg_right H₂ HR
    rw [add_div] at HH
    exact HH.trans (add_le_add_left (target_tail_card_bound s hs k J hk a b
      (by linarith)) _)
  change dist F I < ε
  change dist P (IJ J) < ε/3 at ht
  change dist (IJ J) I < ε/3 at HJ
  rw [Real.dist_eq, abs_lt] at ht HJ ⊢
  constructor <;> linarith [hp.1,hp.2,ht.1,ht.2,HJ.1,HJ.2,HK]

end ErdosT3
