import ErdosGapDensityLimit

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

theorem square_mod_four_even (u : ℕ) :
    (u^2 % 4 = 0 ∧ u % 2 = 0) ∨ (u^2 % 4 = 1 ∧ u % 2 = 1) := by
  have H := Nat.mod_lt u (by decide : 0 < 4)
  have HE : u^2%4 = ((u%4)*(u%4))%4 := by rw [pow_two, Nat.mul_mod]
  have HE₂ : u%2 = (u%4)%2 := by omega
  rw [HE,HE₂]
  interval_cases u%4 <;> decide

theorem modular_square_hit_iff (z b w e e' : ℕ) (hb : b ≤ z) (he : e ≤ 1) (he' : e' ≤ 1) :
    (∃ i < w, ∃ u : ℕ, 4*z+2*e=4*b+2*e'+4*i+u^2) ↔
      e = e' ∧ ∃ t : ℕ, t^2 ≤ z-b ∧ z-b-t^2 < w := by
  constructor
  · rintro ⟨i,hi,u,hu⟩
    have H := square_mod_four_even u
    have tpar : e = e' ∧ u%2=0 := by rcases H with H|H <;> omega
    let t := u/2
    have ht : u=2*t := by dsimp [t]; omega
    have HE : u^2=4*t^2 := by rw [ht]; ring
    rw [HE] at hu
    exact ⟨tpar.1,t,by omega,by omega⟩
  · rintro ⟨rfl,t,ht,hwt⟩
    refine ⟨z-b-t^2,hwt,2*t,?_⟩
    have HE : (2*t)^2=4*t^2 := by ring
    rw [HE]
    omega

theorem original_block_hit_iff (s : ℝ) (hs : 1 < s) (k j t : ℕ) (hjk : j ≤ k) :
    (∃ b ∈ SquareResidual.block s j, ∃ u : ℕ,
      4*(t+SquareResidual.b s k)+2*(k%2)=b+u^2) ↔
      k%2=j%2 ∧ ∃ v : ℕ, v^2 ≤ t+SquareResidual.b s k-SquareResidual.b s j ∧
        t+SquareResidual.b s k-SquareResidual.b s j-v^2 < SquareResidual.w s j := by
  have hb : SquareResidual.b s j ≤ t+SquareResidual.b s k := by
    apply le_trans _ (Nat.le_add_left _ _)
    apply Nat.floor_mono
    have HH := pow_le_pow_right₀ hs.le hjk
    gcongr
  rw [← modular_square_hit_iff _ _ _ _ _ hb (by omega) (by omega)]
  constructor
  · rintro ⟨b,hb,u,hu⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨i,mem_range.mp hi,u,by simpa only [SquareResidual.lo,add_assoc] using hu⟩
  · rintro ⟨i,hi,u,hu⟩
    refine ⟨SquareResidual.lo s j+4*i,Finset.mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,u,?_⟩
    simpa only [SquareResidual.lo,add_assoc] using hu

theorem parity_index_iff (j k : ℕ) : j < k ∧ j%2=k%2 ↔
    ∃ l : ℕ, 2*(l+1) ≤ k ∧ j=k-2*(l+1) := by
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨(k-j)/2-1,by omega,by omega⟩
  · rintro ⟨l,h,rfl⟩
    omega

theorem original_past_gap_membership (s : ℝ) (hs : 1 < s) (k t : ℕ) (a b : ℝ) :
    t ∈ allPastTargetGapSet s k a b ↔
      t ∈ naturalSamples ((s^k)^2) a b ∧
      ∀ j < k, ¬ ∃ offset ∈ SquareResidual.block s j, ∃ u : ℕ,
        4*(t+SquareResidual.b s k)+2*(k%2)=offset+u^2 := by
  classical
  unfold allPastTargetGapSet
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro ht
  constructor
  · intro H j hj hp
    obtain ⟨he,h⟩ := (original_block_hit_iff s hs k j t hj.le).mp hp
    obtain ⟨l,hl,rfl⟩ := (parity_index_iff j k).mp ⟨hj,he.symm⟩
    exact H l hl h
  · intro H l hl Hhit
    let j := k-2*(l+1)
    have hj : j < k ∧ j%2=k%2 := (parity_index_iff j k).mpr ⟨l,hl,rfl⟩
    exact H j hj.1 ((original_block_hit_iff s hs k j t hj.1.le).mpr ⟨hj.2.symm,Hhit⟩)


noncomputable def originalTarget (s : ℝ) (k t : ℕ) : ℕ :=
  4*(t+SquareResidual.b s k)+2*(k%2)

noncomputable def originalSeedHits (s : ℝ) (k : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (naturalSamples ((s^k)^2) a b).filter
    (fun t => ∃ c ∈ ({1,2}:Finset ℕ), ∃ u : ℕ, originalTarget s k t = c+u^2)

theorem original_seed_hits_bound (s : ℝ) (hs : 1 < s) (k : ℕ) (a b : ℝ) (hb : 0 < b) :
    ((originalSeedHits s k a b).card:ℝ)/(s^k)^2 ≤
      (2*(Real.sqrt (4*b+6)+2))/s^k := by
  let R := s^k
  let M := Real.sqrt (4*b+6)
  let N := ⌈M*R⌉₊
  let W := (originalSeedHits s k a b).image (originalTarget s k)
  have hR : 0 < R := pow_pos (by linarith) _
  have hr : 1 ≤ R := one_le_pow₀ hs.le
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have H (n : ℕ) (hn : n ∈ W) :
      ∃ c ∈ ({1,2}:Finset ℕ), ∃ u ≤ N, n=c+u^2 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    simp only [originalSeedHits,Finset.mem_filter] at ht
    obtain ⟨ht',c,hc,u,hu⟩ := ht
    have Hₜ := (div_lt_iff₀ (sq_pos_of_pos hR)).mp ((natural_sample_membership (sq_pos_of_pos hR) t).mp ht').2
    have Hₖ := SquareResidual.low_b s k
    have Hᵤ := congrArg (fun x : ℕ => (x:ℝ)) hu
    unfold originalTarget at Hᵤ
    push_cast at Hᵤ
    have HE : ((k%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show k%2 ≤ 1 by omega)
    have HR : 1 ≤ R^2 := one_le_pow₀ hr
    have HC : 0 ≤ (c:ℝ) := Nat.cast_nonneg _
    have HB : (u:ℝ)^2 ≤ (4*b+6)*R^2 := by
      change (SquareResidual.b s k:ℝ) ≤ R^2 at Hₖ
      linarith only [Hₜ,Hₖ,Hᵤ,HE,HR,HC]
    have HZ := Real.sqrt_le_sqrt HB
    rw [Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_mul (by linarith : 0 ≤ 4*b+6),Real.sqrt_sq hR.le] at HZ
    exact ⟨c,hc,u,Nat.cast_le.mp (HZ.trans (Nat.le_ceil _)),hu⟩
  have HC := square_window_tail_card ({1,2}:Finset ℕ) W N H
  have HI : Function.Injective (originalTarget s k) := by
    intro x y he
    unfold originalTarget at he
    omega
  have HW : W.card = (originalSeedHits s k a b).card := card_image_of_injective _ HI
  have HC' : ((originalSeedHits s k a b).card:ℝ) ≤ 2*((N:ℝ)+1) := by
    rw [HW] at HC
    norm_num at HC
    exact_mod_cast HC
  have HN : (N:ℝ)+1 ≤ (M+2)*R := by
    have HD := Nat.ceil_lt_add_one (mul_nonneg hM hR.le)
    dsimp [N]
    nlinarith only [HD,hr]
  calc
    _ ≤ (2*((M+2)*R))/R^2 := div_le_div_of_nonneg_right
      (HC'.trans (mul_le_mul_of_nonneg_left HN (by norm_num))) (sq_nonneg _)
    _ = _ := by change (2*((M+2)*R))/R^2=2*(M+2)/R; field_simp [hR.ne']; ring

noncomputable def seededOriginalGapSet (s : ℝ) (k : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (allPastTargetGapSet s k a b) \ (originalSeedHits s k a b)

theorem seeded_original_density (s : ℝ) (hs : 4/3 ≤ s) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun k : ℕ => ((seededOriginalGapSet s k a b).card:ℝ)/(s^k)^2) atTop
      (𝓝 (∫ y in a..b, gapProfile ((s^2)⁻¹) (Real.sqrt y))) := by
  classical
  have hs' : 1 < s := by linarith
  have hb : 0 < b := ha.trans hab
  let G := fun k : ℕ => ((allPastTargetGapSet s k a b).card:ℝ)/(s^k)^2
  let F := fun k : ℕ => ((seededOriginalGapSet s k a b).card:ℝ)/(s^k)^2
  let E := fun k : ℕ => (2*(Real.sqrt (4*b+6)+2))/s^k
  have H : Tendsto G atTop (𝓝 (∫ y in a..b, gapProfile ((s^2)⁻¹) (Real.sqrt y))) :=
    all_past_target_gap_density s hs ha hab
  have HE : Tendsto E atTop (𝓝 0) := by
    simpa [E,div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt hs')).const_mul (2*(Real.sqrt (4*b+6)+2))
  have HL := H.sub HE
  rw [sub_zero] at HL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le HL H (fun k => ?_) (fun k => ?_)
  · have H0 : (allPastTargetGapSet s k a b).card ≤ (seededOriginalGapSet s k a b).card+
        (originalSeedHits s k a b).card := by
      apply (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro t ht
      by_cases h : t ∈ originalSeedHits s k a b
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht,h⟩)
    have H1 : ((allPastTargetGapSet s k a b).card:ℝ) ≤ (seededOriginalGapSet s k a b).card+
        (originalSeedHits s k a b).card := by exact_mod_cast H0
    have H2 := div_le_div_of_nonneg_right H1 (sq_nonneg (s^k))
    rw [add_div] at H2
    apply (sub_le_iff_le_add).2
    exact H2.trans (add_le_add_left (original_seed_hits_bound s hs' k a b hb) _)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg (s^k))
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset : (seededOriginalGapSet s k a b).card ≤
      (allPastTargetGapSet s k a b).card)

theorem exterior_future_excluded (s : ℝ) (hs : 1 < s) (a b : ℝ) (hb : b<s^4-1) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ naturalSamples ((s^k)^2) a b, ∀ j > k,
      ¬ ∃ offset ∈ SquareResidual.block s j, ∃ u : ℕ, originalTarget s k t = offset+u^2 := by
  have hs0 : 0 < s := by linarith
  have hGap : 0 < s^4-1-b := by linarith
  have H := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hs (by decide : 2 ≠ 0)))
  have HE : ∀ᶠ k : ℕ in atTop, 1/(s^4-1-b) ≤ (s^k)^2 := by
    simpa only [← pow_mul,Nat.mul_comm] using (tendsto_atTop.mp H (1/(s^4-1-b)))
  filter_upwards [HE] with k hk t ht j hj hhit
  obtain ⟨offset,hoff,u,HU⟩ := hhit
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hoff
  have Hpa : k%2 = j%2 := by
    dsimp [originalTarget,SquareResidual.lo] at HU
    rcases square_mod_four_even u with H|H <;> omega
  have hj₂ : k+2 ≤ j := by omega
  have Hr : 0 < (s^k)^2 := sq_pos_of_pos (pow_pos hs0 _)
  have Ht := (div_lt_iff₀ Hr).mp ((natural_sample_membership Hr t).mp ht).2
  have Hb := SquareResidual.low_b s k
  have Hfloor := SquareResidual.high_b s j
  have Hpow : (s^k)^2*s^4 ≤ (s^j)^2 := by
    rw [show (s^k)^2*s^4=(s^(k+2))^2 by rw [pow_add]; ring]
    have h := pow_le_pow_right₀ hs.le hj₂
    gcongr
  have hk' : 1 ≤ (s^k)^2*(s^4-1-b) := (div_le_iff₀ hGap).mp hk
  have HD : (t:ℝ)+(SquareResidual.b s k:ℝ) < SquareResidual.b s j := by
    linarith only [Ht,Hb,Hfloor,Hpow,hk']
  have HD' : t+SquareResidual.b s k < SquareResidual.b s j := by exact_mod_cast HD
  dsimp [originalTarget,SquareResidual.lo] at HU
  omega


def ExteriorOffset (s : ℝ) (k c : ℕ) : Prop :=
  c = 1 ∨ c = 2 ∨ ∃ j : ℕ, j ≠ k ∧ c ∈ SquareResidual.block s j

noncomputable def originalExteriorGapSet (s : ℝ) (k : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (naturalSamples ((s^k)^2) a b).filter
    (fun t => ∀ c, ExteriorOffset s k c → ¬ ∃ u : ℕ, originalTarget s k t = c+u^2)

theorem seeded_gap_eq_exterior_eventual (s : ℝ) (hs : 1 < s) {a b : ℝ} (hb : b<s^4-1) :
    ∀ᶠ k : ℕ in atTop, seededOriginalGapSet s k a b = originalExteriorGapSet s k a b := by
  classical
  filter_upwards [exterior_future_excluded s hs a b hb] with k hk
  ext t
  simp only [seededOriginalGapSet,originalExteriorGapSet,Finset.mem_sdiff,Finset.mem_filter,
    original_past_gap_membership s hs]
  simp only [originalSeedHits,Finset.mem_filter]
  constructor
  · intro H
    obtain ⟨⟨ht,hpast⟩,hseed⟩ := H
    refine ⟨ht,?_⟩
    intro c Hc hu
    rcases Hc with h|h|⟨j,hjk,hc⟩
    · exact hseed ⟨ht,c,by simp [h],hu⟩
    · exact hseed ⟨ht,c,by simp [h],hu⟩
    · rcases lt_or_gt_of_ne hjk with h|h
      · exact hpast j h ⟨c,hc,hu⟩
      · exact hk t ht j h ⟨c,hc,hu⟩
  · rintro ⟨ht,H⟩
    refine ⟨⟨ht,?_⟩,?_⟩
    · rintro j hj ⟨c,hc,hu⟩
      exact H c (Or.inr (Or.inr ⟨j,hj.ne,hc⟩)) hu
    · rintro ⟨_,c,hc,hu⟩
      have hh : c=1 ∨ c=2 := by simpa using hc
      exact H c (hh.elim Or.inl (fun h => Or.inr (Or.inl h))) hu

/-- All offsets of the original construction except the replaced block
    are tested, including the two seed offsets and both parity families.
    Positive windows stay strictly inside the next same-family origin. -/
theorem original_exterior_gap_density (s : ℝ) (hs : 4/3 ≤ s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b<s^4-1) :
    Tendsto (fun k : ℕ => ((originalExteriorGapSet s k a b).card:ℝ)/(s^k)^2) atTop
      (𝓝 (∫ y in a..b, gapProfile ((s^2)⁻¹) (Real.sqrt y))) := by
  refine (seeded_original_density s hs ha hab).congr' ?_
  exact (seeded_gap_eq_exterior_eventual s (by linarith) (a:=a) hb).mono (fun k hk => by simp only [hk])

end ErdosT3
