import ErdosSubstituteCapacity

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

noncomputable def prefixCandidateMass {J : ℕ} (s x : ℝ) : ℝ :=
  ∏ l : Fin J, max 0 (1-limitTargetRamp s l.val (x^2))

theorem prefix_candidate_mass_integrals_limit (s : ℝ) (hs : 1 < s) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    Tendsto (fun J : ℕ => ∫ x in a..b, prefixCandidateMass (J:=J) s x) atTop
      (𝓝 (∫ x in a..b, gapProfile ((s^2)⁻¹) x)) := by
  let q := (s^2)⁻¹
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hs (by decide))
  obtain ⟨_,HCont,HUnif⟩ := gap_profile_analytic hq₀ hq₁ ha
  have EJ (J : ℕ) (x : ℝ) : prefixCandidateMass (J:=J) s x =
      ∏ l ∈ range J, (1-gapTerm q l (Real.sqrt (x^2))) := by
    unfold prefixCandidateMass
    rw [← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro l hl
    rw [max_eq_right (sub_nonneg.mpr (limit_target_ramp_le_one s hs l.val (sq_nonneg x))),
      limit_target_ramp_eq_gap_term s hs l.val (sq_nonneg x)]
  have HC (J : ℕ) : ContinuousOn (prefixCandidateMass (J:=J) s) (Set.Icc a b) := by
    unfold prefixCandidateMass
    apply continuousOn_finset_prod
    intro l hl
    apply continuous_max.comp_continuousOn (continuousOn_const.prodMk (continuousOn_const.sub ?_))
    refine (limit_target_ramp_continuous s hs l.val (a^2) (b^2) (sq_pos_of_pos ha)).comp (by fun_prop) ?_
    intro x hx
    exact ⟨pow_le_pow_left₀ ha.le hx.1 _,pow_le_pow_left₀ (ha.le.trans hx.1) hx.2 _⟩
  have hI : IntervalIntegrable (gapProfile q) volume a b := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hab.le]
    exact HCont.mono (fun x hx => hx.1))
  have hIJ (J : ℕ) : IntervalIntegrable (prefixCandidateMass (J:=J) s) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab.le]; exact HC J)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(b-a))
  have hd : 0 < δ := div_pos hε (mul_pos (by norm_num) (sub_pos.mpr hab))
  rw [Metric.tendstoUniformlyOn_iff] at HUnif
  filter_upwards [HUnif δ hd] with J HH
  have Ha (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |prefixCandidateMass (J:=J) s x-gapProfile q x| ≤ δ := by
    rw [EJ,Real.sqrt_sq (ha.le.trans hx.1)]
    have H := HH _ hx.1
    rw [Real.dist_eq,abs_sub_comm] at H
    exact H.le
  let v := fun x => prefixCandidateMass (J:=J) s x-gapProfile q x
  have HV : IntervalIntegrable v volume a b := (hIJ J).sub hI
  have H := (intervalIntegral.abs_integral_le_integral_abs (f:=v) hab.le).trans
    (intervalIntegral.integral_mono_on hab.le HV.abs continuous_const.continuousOn.intervalIntegrable Ha)
  rw [intervalIntegral.integral_sub (hIJ J) hI,intervalIntegral.integral_const,smul_eq_mul] at H
  rw [Real.dist_eq]
  have HE : (b-a)*δ = ε/2 := by dsimp [δ]; field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
  exact H.trans_lt (by rw [HE]; linarith)

theorem candidate_mass_integral_extended {J : ℕ} (s : ℝ) (hs : 4/3 ≤ s)
    {a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 ≤ δ) (hδα : δ < a) :
    (∫ x in (a-δ)..(b+δ), prefixCandidateMass (J:=J) s x) ≤
      (∫ x in a..b, prefixCandidateMass (J:=J) s x)+2*δ := by
  let f := prefixCandidateMass (J:=J) s
  have hs' : 1 < s := by linarith
  have h0 : 0 < a-δ := sub_pos.mpr hδα
  have hb : b ≤ b+δ := by linarith
  have ha' : a-δ ≤ a := by linarith
  have HF : ContinuousOn f (Set.Icc (a-δ) (b+δ)) := by
    unfold f prefixCandidateMass
    apply continuousOn_finset_prod
    intro l hl
    apply continuous_max.comp_continuousOn (continuousOn_const.prodMk (continuousOn_const.sub ?_))
    refine (limit_target_ramp_continuous s hs' l.val ((a-δ)^2) ((b+δ)^2) (sq_pos_of_pos h0)).comp
      (by fun_prop) ?_
    intro x hx
    exact ⟨pow_le_pow_left₀ h0.le hx.1 _,pow_le_pow_left₀ (h0.le.trans hx.1) hx.2 _⟩
  have H1 : ∀ x : ℝ, f x ≤ 1 := by
    intro x
    unfold f prefixCandidateMass
    apply prod_le_one (fun _ _ => le_max_left ..)
    intro l hl
    apply max_le zero_le_one
    have H : 0 ≤ limitTargetRamp s l.val (x^2) := by
      unfold limitTargetRamp
      exact div_nonneg (mul_nonneg (SquareResidual.coef_pos s hs).le (by positivity)) (Real.sqrt_nonneg _)
    linarith
  have HInt (x y : ℝ) (hx : a-δ ≤ x) (hxy : x ≤ y) (hy : y ≤ b+δ) :
      IntervalIntegrable f volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact HF.mono (fun _ h => ⟨hx.trans h.1,h.2.trans hy⟩)
  have HIa := HInt _ _ le_rfl ha' (hab.le.trans hb)
  have HIb := HInt _ _ ha' hab.le hb
  have HIc := HInt _ _ (ha'.trans hab.le) hb le_rfl
  have HIab := HInt _ _ le_rfl (ha'.trans hab.le) hb
  have Hsum1 := intervalIntegral.integral_add_adjacent_intervals HIa HIb
  have Hsum2 := intervalIntegral.integral_add_adjacent_intervals HIab HIc
  have Hlo := intervalIntegral.integral_mono_on ha' HIa continuous_const.continuousOn.intervalIntegrable
    (fun x _ => H1 x)
  have Hhi := intervalIntegral.integral_mono_on hb HIc continuous_const.continuousOn.intervalIntegrable
    (fun x _ => H1 x)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at Hlo Hhi
  change (∫ x in (a-δ)..(b+δ), f x) ≤ (∫ x in a..b, f x)+2*δ
  linarith

theorem exterior_substitute_capacity (s : ℝ) (hs : 4/3 ≤ s)
    (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k)
    (hUt : Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0))
    {α β : ℝ} (hα : 0 < α) (hβ : α < β) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ c : ℕ,
      |(c:ℝ)-4*SquareResidual.b s k| ≤ U k →
      ((originalExteriorHits s k c (α^2) (β^2)).card:ℝ)/s^k ≤
        (∫ x in α..β, gapProfile ((s^2)⁻¹) x)+ε := by
  intro ε hε
  have hs' : 1 < s := by linarith
  let δ := min (α/2) (ε/16)
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have hδα : δ < α := (min_le_left ..).trans_lt (by linarith)
  have hδε : 2*δ ≤ ε/8 := by linarith [min_le_right (α/2) (ε/16)]
  have hlow : 0 < α-δ := sub_pos.mpr hδα
  have hbw : α-δ < β+δ := by linarith
  have hgap1 : 0 < (β+δ)^2-β^2 := by
    nlinarith [mul_pos (show 0<β by linarith) hd,sq_nonneg δ]
  have hgap2 : 0 < α^2-(α-δ)^2 := by
    nlinarith [mul_pos (show 0<α-δ by linarith) hd,sq_nonneg δ]
  have hden : 0 < β+δ+1 := by linarith
  obtain ⟨η,hη,hηu⟩ := exists_between (lt_min hgap1 (div_pos hgap2 hden))
  have hη₁ := hηu.trans_le (min_le_left _ _)
  have hη₂ : η*(β+δ)+η < α^2-(α-δ)^2 := by
    have H := (lt_div_iff₀ hden).mp (hηu.trans_le (min_le_right _ _))
    linarith
  let B := ∫ x in α..β, gapProfile ((s^2)⁻¹) x
  have hB : 0 ≤ B := by
    have Hq : 0 < (s^2)⁻¹ := by positivity
    have Hq₁ : (s^2)⁻¹<1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hs' (by decide))
    exact intervalIntegral.integral_nonneg hβ.le
      (fun _ hx => (gap_profile_analytic Hq Hq₁ hα).1 _ hx.1 |>.le)
  obtain ⟨J,HJ⟩ := ((tendsto_order.mp (prefix_candidate_mass_integrals_limit s hs' hα hβ)).2
    (B+ε/4) (by linarith)).exists
  have hUt' : Tendsto (fun k => (U k+2)/(s^k)^2) atTop (𝓝 0) := by
    have D := ((SquareResidual.invscale s hs).pow 2).const_mul (2:ℝ)
    have H := hUt.add D
    simpa [add_div,div_pow,one_pow,mul_one_div,zero_mul,zero_pow (by decide : 2≠0)] using H
  have hUC := prefix_candidate_gap_density_uniform (J:=J) s hs (fun k => U k+2)
    (fun k => add_nonneg (hU k) (by norm_num)) hUt' hlow hbw (ε/4) (by positivity)
  have hbig : ∀ᶠ k : ℕ in atTop, 3 ≤ (s^k)^2 := by
    have H := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hs' (by decide : 2≠0))
    simpa only [← pow_mul,Nat.mul_comm] using (tendsto_atTop.mp H (3:ℝ))
  filter_upwards [hUC, hbig,(tendsto_order.mp hUt).2 1 zero_lt_one,
    (tendsto_order.mp hUt').2 η hη,(tendsto_order.mp (SquareResidual.invscale s hs)).2 η hη,
    eventually_ge_atTop (2*J)] with k hkc hkbig hkU hkU' hkInv hk c hNear
  have hR : 0 < s^k := pow_pos (by linarith) _
  have HC : 2 ≤ c := by
    have H₁ := SquareResidual.high_b s k
    have H₂ := (div_lt_iff₀ (sq_pos_of_pos hR)).mp hkU
    have H₃ := (abs_le.mp hNear).1
    have HC' : (2:ℝ) ≤ c := by linarith only [H₁,H₂,H₃,hkbig]
    exact_mod_cast HC'
  rcases exterior_hits_le_prefix_candidates (J:=J) s hs' k c HC hα hβ hd hδα hη hη₁ hη₂
    (hU k) hNear hkU'.le hkInv.le hk with H|⟨p,d,hp,hd',HC⟩
  · simp [H]
    linarith
  · have Hcount := hkc p d hp hd'
    have HB := (abs_lt.mp Hcount).2
    have HS := candidate_mass_integral_extended (J:=J) s hs hα hβ hd.le hδα
    have HC' : ((originalExteriorHits s k c (α^2) (β^2)).card:ℝ) ≤
        prefixCandidateGapCount (J:=J) s k p d (α-δ) (β+δ) := by exact_mod_cast HC
    change (∫ x in α..β, prefixCandidateMass (J:=J) s x) < B+ε/4 at HJ
    change (prefixCandidateGapCount (J:=J) s k p d (α-δ) (β+δ):ℝ)/s^k-
      (∫ x in (α-δ)..(β+δ), prefixCandidateMass (J:=J) s x) < ε/4 at HB
    exact (div_le_div_of_nonneg_right HC' hR.le).trans (by linarith [HS,HJ,HB,hδε])

end ErdosT3
