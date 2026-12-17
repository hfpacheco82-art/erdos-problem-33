import ErdosOwnerGeometry
import ErdosExteriorRigidity

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

noncomputable def ownerPrefixRoots (s : ℝ) (k i J : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (naturalSamples (s^k) a b).filter (fun t =>
    ∀ l : Fin J, ¬ ∃ u : ℕ, u^2 ≤ ownerRadicand s k i (k-2*(l.val+1)) t ∧
      ownerRadicand s k i (k-2*(l.val+1)) t-u^2 < SquareResidual.w s (k-2*(l.val+1)))

noncomputable def ownerPrivateRoots (s : ℝ) (k i : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (naturalSamples (s^k) a b).filter (fun t =>
    ∀ c : ℕ, SquareResidual.A s c → ∀ u : ℕ, ownerWitnessTarget s k i t=c+u^2 →
      c=ownerOffset s k i ∧ u=2*t)

theorem owner_prefix_card (s : ℝ) (k i J : ℕ) (a b : ℝ) :
    (ownerPrefixRoots s k i J a b).card =
      prefixCandidateGapCount (J:=J) s k 0 (SquareResidual.b s k+i) a b := by
  classical
  unfold ownerPrefixRoots prefixCandidateGapCount
  congr 1
  ext t
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro ht
  apply forall_congr'
  intro l
  have E : ownerRadicand s k i (k-2*(l.val+1)) t =
      oldCandidateOrigin s k l.val 0 (SquareResidual.b s k+i) t := by
    unfold ownerRadicand oldCandidateOrigin
    omega
  rw [E]

theorem owner_geometry_eventual (s : ℝ) (hs : 4/3 ≤ s) (ε α β : ℝ)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hα : 0 < α) (hβ : α < β)
    (hαc : SquareResidual.coef s*(1-ε)<α) (hβc : β<SquareResidual.coef s) :
    ∀ᶠ k : ℕ in atTop, ∀ i < SquareResidual.w s k,
      ε*(SquareResidual.w s k:ℝ) ≤ i → (i:ℝ) ≤ (1-ε)*SquareResidual.w s k →
      ∀ t ∈ naturalSamples (s^k) α β,
      0 < t ∧ i < 2*t+1 ∧ SquareResidual.w s k-1-i < 2*t-1 ∧
      ownerWitnessTarget s k i t < 4*SquareResidual.b s (k+2)+2 ∧
      ∀ j > k, ¬ ∃ c ∈ SquareResidual.block s j, ∃ u : ℕ, ownerWitnessTarget s k i t=c+u^2 := by
  classical
  have hs' : 1 < s := by linarith
  have hs0 : 0 < s := by linarith
  have hβ₀ := hα.trans hβ
  have hκ : 0 < SquareResidual.coef s := SquareResidual.coef_pos s hs
  have Hκ : (SquareResidual.coef s)^2=s^4-1 := Real.sq_sqrt (Real.sqrt_pos.mp hκ).le
  have hb : β^2 < s^4-1 := (pow_lt_pow_left₀ hβc hβ₀.le (by decide : 2≠0)).trans_eq Hκ
  obtain ⟨B,hB,hB'⟩ := exists_between hb
  have hAr : α^2 < β^2 := pow_lt_pow_left₀ hβ hα.le (by decide : 2≠0)
  have Hw := original_width_scale s hs
  have Hwi := SquareResidual.invscale s hs
  have Hwidth := (Hw.const_mul (1-ε)).add Hwi
  rw [add_zero] at Hwidth
  have Hwidth' := (tendsto_order.mp Hwidth).2 (2*α)
    (by linarith only [hαc,show (1-ε)*(2*SquareResidual.coef s)=2*(SquareResidual.coef s*(1-ε)) by ring])
  have Hsmall := Hw.mul Hwi
  rw [mul_zero] at Hsmall
  have Hs := (tendsto_order.mp Hsmall).2 (B-β^2) (sub_pos.mpr hB)
  have inverse2 := Hwi.pow 2
  rw [zero_pow (by decide : 2≠0)] at inverse2
  have Hf := (tendsto_order.mp inverse2).2 (s^4-1-B) (by linarith)
  filter_upwards [Hwidth',Hs,Hf,exterior_future_excluded s hs' (α^2) B hB'] with
    k hwide hsmall hfloor hfuture i hi hiLo hiHi t ht
  let R := s^k
  have hR : 0 < R := pow_pos hs0 _
  have hR₂ : 0 < R^2 := sq_pos_of_pos hR
  have ht' := (natural_sample_membership hR t).mp ht
  have Htl := (le_div_iff₀ hR).mp ht'.1
  have Htpos : 0 < (t:ℝ) := (mul_pos hα hR).trans_le Htl
  have Ht : 0 < t := by exact_mod_cast Htpos
  have Hi : (i:ℝ) ≤ SquareResidual.w s k := by exact_mod_cast hi.le
  have Hwide : (1-ε)*(SquareResidual.w s k:ℝ)+1 < 2*α*R := by
    apply (div_lt_iff₀ hR).mp
    convert hwide using 1
    ring
  have HiL : i < 2*t+1 := by
    have H : (i:ℝ)<2*(t:ℝ)+1 := by linarith
    exact_mod_cast H
  have HiR : SquareResidual.w s k-1-i < 2*t-1 := by
    have H : (SquareResidual.w s k:ℝ)-(i:ℝ) < 2*(t:ℝ)-1 := by linarith
    have HH : ((SquareResidual.w s k-i:ℕ):ℝ) < ((2*t-1:ℕ):ℝ) := by
      rw [Nat.cast_sub hi.le,Nat.cast_sub (by omega : 1≤2*t)]
      push_cast
      exact H
    exact (by omega : SquareResidual.w s k-1-i ≤ SquareResidual.w s k-i).trans_lt (by exact_mod_cast HH)
  let z := i+t^2
  have Hz' : (z:ℝ)/R^2 ∈ Set.Ico (α^2) B := by
    have Hsq : ((t:ℝ)/R)^2 < β^2 := pow_lt_pow_left₀ ht'.2 (by positivity) (by decide)
    have Hsqa : α^2 ≤ ((t:ℝ)/R)^2 := pow_le_pow_left₀ hα.le ht'.1 _
    have Hic : (i:ℝ)/R^2 < B-β^2 := by
      refine (div_le_div_of_nonneg_right Hi hR₂.le).trans_lt ?_
      convert hsmall using 1
      dsimp [R]; ring
    have Hz : (z:ℝ)/R^2 = (i:ℝ)/R^2+((t:ℝ)/R)^2 := by dsimp [z]; push_cast; rw [add_div,div_pow]
    rw [Set.mem_Ico,Hz]
    exact ⟨by linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) i) hR₂.le],by linarith⟩
  have HM : z ∈ naturalSamples (R^2) (α^2) B := (natural_sample_membership hR₂ _).mpr Hz'
  have Hpos : z+SquareResidual.b s k < SquareResidual.b s (k+2) := by
    have H₀ := (div_lt_iff₀ hR₂).mp Hz'.2
    have HF : (1:ℝ) < (s^4-1-B)*R^2 := by
      apply (div_lt_iff₀ hR₂).mp
      simpa only [div_pow,one_pow] using hfloor
    have HH := SquareResidual.high_b s (k+2)
    have Hpow : (s^(k+2))^2 = R^2*s^4 := by dsimp [R]; rw [pow_add]; ring
    rw [Hpow] at HH
    have HB := SquareResidual.low_b s k
    change (SquareResidual.b s k:ℝ) ≤ R^2 at HB
    have HE : (z:ℝ)+(SquareResidual.b s k:ℝ) < SquareResidual.b s (k+2) := by linarith only [H₀,HF,HH,HB]
    exact_mod_cast HE
  have Htarget : ownerWitnessTarget s k i t < 4*SquareResidual.b s (k+2)+2 := by
    rw [owner_target_as_original]
    unfold originalTarget
    change 4*(z+SquareResidual.b s k)+2*(k%2)<_
    omega
  refine ⟨Ht,HiL,HiR,Htarget,?_⟩
  intro j hj
  rw [owner_target_as_original]
  exact hfuture z HM j hj


theorem owner_prefix_control (s : ℝ) (hs : 1 < s) (k i J : ℕ) {a b : ℝ}
    (hi : i < SquareResidual.w s k)
    (hgeom : ∀ t ∈ naturalSamples (s^k) a b,
      0 < t ∧ i < 2*t+1 ∧ SquareResidual.w s k-1-i < 2*t-1 ∧
      ∀ j > k, ¬ ∃ c ∈ SquareResidual.block s j, ∃ u : ℕ, ownerWitnessTarget s k i t=c+u^2) :
    (ownerPrefixRoots s k i J a b).card ≤
      (ownerPrivateRoots s k i a b).card + (ownerDeepTail s k i J a b).card+
        (ownerSeedHits s k i a b).card := by
  classical
  have Hsub : ownerPrefixRoots s k i J a b ⊆
      (ownerPrivateRoots s k i a b ∪ ownerDeepTail s k i J a b) ∪ ownerSeedHits s k i a b := by
    intro t ht
    obtain ⟨hts,htp⟩ : t ∈ naturalSamples (s^k) a b ∧
        ∀ l : Fin J, ¬ ∃ u, u^2 ≤ ownerRadicand s k i (k-2*(l.val+1)) t ∧
          ownerRadicand s k i (k-2*(l.val+1)) t-u^2 < SquareResidual.w s (k-2*(l.val+1)) := by
      simpa only [ownerPrefixRoots,Finset.mem_filter] using ht
    have hg := hgeom t hts
    by_cases hseed : t ∈ ownerSeedHits s k i a b
    · exact Finset.mem_union_right _ hseed
    · by_cases htail : t ∈ ownerDeepTail s k i J a b
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ htail)
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        simp only [ownerPrivateRoots,Finset.mem_filter]
        refine ⟨hts,?_⟩
        intro c hc u hu
        rcases hc with h|h|⟨j,hj⟩
        · apply (hseed _).elim
          simp only [ownerSeedHits,Finset.mem_filter]
          exact ⟨hts,c,by simp [h],u,hu⟩
        · apply (hseed _).elim
          simp only [ownerSeedHits,Finset.mem_filter]
          exact ⟨hts,c,by simp [h],u,hu⟩
        · rcases lt_trichotomy j k with h|heq|h
          · have HH : originalTarget s k (i+t^2)=c+u^2 := by rw [← owner_target_as_original]; exact hu
            obtain ⟨hpar,hHit⟩ := (original_block_hit_iff s hs k j (i+t^2) h.le).mp ⟨c,hj,u,HH⟩
            obtain ⟨l,hl,hidx⟩ := (parity_index_iff j k).mp ⟨h,hpar.symm⟩
            have He : (i+t^2)+SquareResidual.b s k-SquareResidual.b s j = ownerRadicand s k i j t := by
              unfold ownerRadicand
              omega
            rw [He] at hHit
            by_cases hJ : l < J
            · subst j
              exact (htp ⟨l,hJ⟩ hHit).elim
            · apply (htail _).elim
              apply mem_biUnion.mpr
              refine ⟨j,mem_range.mpr (by omega),?_⟩
              simp only [ownerOldHits,Finset.mem_filter]
              exact ⟨hts,hHit⟩
          · subst j
            exact owner_target_only_own_offset s k i t c u hi hg.1 hg.2.1 hg.2.2.1 hj hu
          · exact (hg.2.2.2 j h ⟨c,hj,u,hu⟩).elim
  exact (Finset.card_le_card Hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

/-- Uniform quantitative private witnesses for each central owner. Both
    the current block and every earlier/later offset, including seeds,
    are included in the uniqueness test. -/
theorem owner_private_witnesses_uniform (s : ℝ) (hs : 4/3 ≤ s) (ε : ℝ)
    (he : 0 < ε) (he₁ : ε < 1/2) :
    ∃ α β C : ℝ, 0 < α ∧ α < β ∧ 0 < C ∧
      ∀ᶠ k : ℕ in atTop, ∀ i < SquareResidual.w s k,
        ε*(SquareResidual.w s k:ℝ) ≤ i → (i:ℝ) ≤ (1-ε)*SquareResidual.w s k →
        C*s^k ≤ (ownerPrivateRoots s k i α β).card ∧
        ∀ t ∈ ownerPrivateRoots s k i α β,
          4*SquareResidual.b s k ≤ ownerWitnessTarget s k i t ∧
          ownerWitnessTarget s k i t < 4*SquareResidual.b s (k+2)+2 := by
  classical
  have hs' : 1 < s := by linarith
  let κ := SquareResidual.coef s
  have hκ : 0 < κ := SquareResidual.coef_pos s hs
  have Hκ : κ*(1-ε)<κ := by nlinarith [mul_pos hκ he]
  obtain ⟨α,hακ,hακ'⟩ := exists_between Hκ
  obtain ⟨β,hβ,hβκ⟩ := exists_between hακ'
  have hα : 0 < α := (mul_pos hκ (by linarith)).trans hακ
  let q := (s^2)⁻¹
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hs' (by decide))
  obtain ⟨HP,HC,_⟩ := gap_profile_analytic hq₀ hq₁ hα
  let B := ∫ x in α..β, gapProfile q x
  have hB : 0 < B := intervalIntegral.integral_pos hβ (HC.mono (fun _ hx => hx.1))
    (fun x hx => (HP x hx.1.le).le) ⟨α,left_mem_Icc.mpr hβ.le,HP α le_rfl⟩
  let η := B/8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C,hC,E,hE,hEt,HT⟩ := owner_deep_tail_uniform s hs hα hβ
  obtain ⟨F,hF,hFt,HF⟩ := owner_seed_hits_uniform s hs α β
  have Htail : Tendsto (fun J : ℕ => C*(s^(2*J))⁻¹) atTop (𝓝 0) := by
    have H := (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hs' (by decide : 2≠0)))).const_mul C
    simpa only [← pow_mul,mul_zero] using H
  have HBJ := (tendsto_order.mp (prefix_candidate_mass_integrals_limit s hs' hα hβ)).1
    (B-η) (by linarith)
  obtain ⟨J,⟨hBJ,hTJ⟩,hJ⟩ := ((HBJ.and ((tendsto_order.mp Htail).2 η hη)).and
    (eventually_ge_atTop (1:ℕ))).exists
  let W := 2*SquareResidual.coef s+4
  have hW : 0 ≤ W := by dsimp [W]; linarith
  let U := fun k : ℕ => W*s^k
  have HU : Tendsto (fun k : ℕ => U k/(s^k)^2) atTop (𝓝 0) :=
    linear_envelope_subquadratic s W hs'
  have Hprefix := prefix_candidate_gap_density_uniform (J:=J) s hs U
    (fun k => mul_nonneg hW (pow_nonneg (by linarith) _)) HU hα hβ η hη
  refine ⟨α,β,B/4,hα,hβ,by positivity,?_⟩
  filter_upwards [owner_geometry_eventual s hs ε α β he (by linarith) hα hβ hακ hβκ,
    Hprefix,HT J hJ,(tendsto_order.mp hEt).2 η hη,(tendsto_order.mp hFt).2 η hη] with
    k hk hPre hTail hEt' hFt' i hi hiLo hiHi
  have HG := hk i hi hiLo hiHi
  have Henv : |((SquareResidual.b s k+i:ℕ):ℝ)-SquareResidual.b s k| ≤ U k := by
    push_cast
    rw [add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (by exact_mod_cast hi.le : (i:ℝ) ≤ SquareResidual.w s k).trans (owner_width_le_linear s hs k)
  have Hpre := (abs_lt.mp (hPre 0 (SquareResidual.b s k+i) (by decide) Henv)).1
  have Hraw := owner_prefix_control s hs' k i J hi
    (fun t ht => ⟨(HG t ht).1,(HG t ht).2.1,(HG t ht).2.2.1,(HG t ht).2.2.2.2⟩)
  have Hraw' : ((ownerPrefixRoots s k i J α β).card:ℝ) ≤
      (ownerPrivateRoots s k i α β).card+(ownerDeepTail s k i J α β).card+
        (ownerSeedHits s k i α β).card := by exact_mod_cast Hraw
  have hR : 0 < s^k := pow_pos (by linarith) _
  have Hnorm := div_le_div_of_nonneg_right Hraw' hR.le
  rw [owner_prefix_card,add_div,add_div] at Hnorm
  have Ht := hTail i hi
  have Hf := HF k i hi
  refine ⟨(le_div_iff₀ hR).mp ?_,?_⟩
  · change B/4 ≤ ((ownerPrivateRoots s k i α β).card:ℝ)/s^k
    change B-η < (∫ x in α..β, prefixCandidateMass (J:=J) s x) at hBJ
    change -η < (prefixCandidateGapCount (J:=J) s k 0 (SquareResidual.b s k+i) α β:ℝ)/s^k -
      (∫ x in α..β, prefixCandidateMass (J:=J) s x) at Hpre
    linarith only [Hnorm,Ht,Hf,hBJ,hTJ,hEt',hFt',Hpre,hη,show 8*η=B by dsimp [η]; ring]
  · intro t ht
    have H : t ∈ naturalSamples (s^k) α β := by
      have hh : t ∈ (naturalSamples (s^k) α β).filter _ := ht
      exact (mem_filter.mp hh).1
    exact ⟨by unfold ownerWitnessTarget ownerOffset SquareResidual.lo; omega,(HG t H).2.2.2.1⟩

end ErdosT3
