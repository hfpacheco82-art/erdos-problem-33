import ErdosMovingRamp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

noncomputable def clippedBoxMass {d : Type*} [Fintype d] (q : d → ℝ) : ℝ :=
  ∏ i, max 0 (1-q i)

theorem product_lipschitz_on_unit_box {d : Type*} (S : Finset d) (u v : d → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (ρ : ℝ) (H : ∀ i, |u i-v i| ≤ ρ) :
    |(∏ i ∈ S, u i) - (∏ i ∈ S, v i)| ≤ (S.card:ℝ)*ρ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [prod_insert hj,prod_insert hj,card_insert_of_not_mem hj,Nat.cast_succ]
    let U := ∏ i ∈ S, u i
    let V := ∏ i ∈ S, v i
    have H₀ : u j*U-v j*V = u j*(U-V)+(u j-v j)*V := by ring
    change |u j*U-v j*V| ≤ _
    rw [H₀]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hu j).1,
      abs_of_nonneg (prod_nonneg fun i _ => (hv i).1)]
    have H₁ : u j*|U-V| ≤ (S.card:ℝ)*ρ :=
      (mul_le_of_le_one_left (abs_nonneg _) (hu j).2).trans ih
    have H₂ : |u j-v j| * V ≤ ρ :=
      (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one (fun i _ => (hv i).1)
        (fun i _ => (hv i).2))).trans (H j)
    linarith

theorem clipped_box_mass_lipschitz {d : Type*} [Fintype d] (p q : d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (ρ : ℝ)
    (H : ∀ i, |p i-q i| ≤ ρ) :
    |clippedBoxMass p-clippedBoxMass q| ≤ (Fintype.card d:ℝ)*ρ := by
  have HC (w : d → ℝ) (hw : ∀ i, 0 ≤ w i) (i : d) : 0 ≤ max 0 (1-w i) ∧ max 0 (1-w i) ≤ 1 :=
    ⟨le_max_left .., max_le zero_le_one (by linarith [hw i])⟩
  have HL (i : d) : |max 0 (1-p i)-max 0 (1-q i)| ≤ ρ := by
    rw [max_comm 0 (1-p i),max_comm 0 (1-q i)]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [show (1-p i)-(1-q i)=q i-p i by ring,abs_sub_comm]
    exact H i
  simpa only [clippedBoxMass,Finset.card_univ] using
    product_lipschitz_on_unit_box univ _ _ (HC p hp) (HC q hq) ρ HL

theorem natural_sample_membership {R a b : ℝ} (hR : 0 < R) (j : ℕ) :
    j ∈ naturalSamples R a b ↔ (j:ℝ)/R ∈ Set.Ico a b := by
  simp only [naturalSamples,Finset.mem_Ico,Nat.ceil_le,Nat.lt_ceil,Set.mem_Ico,
    le_div_iff₀ hR,div_lt_iff₀ hR]

theorem natural_moving_counts_subdivide {d : Type*} [Fintype d]
    (R a δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (m : ℕ) (X q : ℕ → d → ℝ) :
    (fractionalMovingWeakCount (naturalSamples R a (a+m*δ)) X q:ℝ) =
      ∑ i ∈ range m, (fractionalMovingWeakCount (naturalSamples R (a+i*δ) (a+(i+1:ℕ)*δ)) X q:ℝ) := by
  classical
  let T := ⌈(a+m*δ)*R⌉₊
  let g := fun j : ℕ => (j:ℝ)*(1/R)
  have he (A B : ℝ) (hb : B ≤ a+m*δ) :
      naturalSamples R A B = meshSlice T g A B := by
    ext j
    rw [natural_sample_membership hR,mem_meshSlice,Set.mem_Ico]
    have hg : g j=(j:ℝ)/R := by simp [g,div_eq_mul_inv]
    rw [hg]
    constructor
    · rintro ⟨hl,hu⟩
      refine ⟨Nat.lt_ceil.2 ?_,hl,hu⟩
      exact (div_lt_iff₀ hR).mp (hu.trans_le hb)
    · exact fun h => h.2
  have hB (i : ℕ) (hi : i ∈ range m) : a+(i+1:ℕ)*δ ≤ a+m*δ := by
    gcongr
    exact mem_range.mp hi
  let f := fun j : ℕ => if ∀ i, q j i ≤ Int.fract (X j i) then (1:ℂ) else 0
  have H := mesh_slice_subdivision m T g a δ hδ f
  rw [← he _ _ le_rfl] at H
  have HH := H.trans (sum_congr rfl fun i hi => by rw [← he _ _ (hB i hi)])
  have E (U : Finset ℕ) : (∑ j ∈ U, f j) = (fractionalMovingWeakCount U X q:ℂ) := by
    unfold f fractionalMovingWeakCount
    rw [← Finset.sum_filter, sum_const,nsmul_eq_mul,mul_one]
  have HE := congrArg Complex.re HH
  simp only [E,Complex.re_sum,Complex.natCast_re] at HE
  exact HE


/-- A deterministic diagonal-free upgrade from fixed thresholds to
    uniformly converging moving thresholds. Works on either physical mesh. -/
theorem moving_weak_boxes_tendsto_integral {d ι : Type*} [Fintype d] (L : Filter ι)
    (a b : ℝ) (hab : a < b) (R : ι → ℝ) (hR : ∀ k, 0 < R k)
    (X Q : ι → ℕ → d → ℝ) (q : ℝ → d → ℝ)
    (hq : ContinuousOn q (Set.Icc a b))
    (hq₀ : ∀ x ∈ Set.Icc a b, ∀ i, 0 ≤ q x i)
    (hQ₀ : ∀ᶠ k in L, ∀ t ∈ naturalSamples (R k) a b, ∀ i, 0 ≤ Q k t i)
    (hQ : ∀ η > 0, ∀ᶠ k in L, ∀ t ∈ naturalSamples (R k) a b, ∀ i,
      |Q k t i - q ((t:ℝ)/R k) i| ≤ η)
    (hB : ∀ A B, a ≤ A → A < B → B ≤ b → ∀ p : d → ℝ, (∀ i, 0 ≤ p i) →
      Tendsto (fun k => (fractionalWeakCount (naturalSamples (R k) A B) (X k) p:ℝ)/R k)
        L (𝓝 ((B-A)*clippedBoxMass p))) :
    Tendsto (fun k => (fractionalMovingWeakCount (naturalSamples (R k) a b) (X k) (Q k):ℝ)/R k)
      L (𝓝 (∫ y in a..b, clippedBoxMass (q y))) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let ρ := ε/(8*(b-a)*((Fintype.card d:ℝ)+1))
  have hs : 0 < b-a := sub_pos.mpr hab
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨η,hη,Hη⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hq) (ρ/2) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-a)/η)
  have hm0 : 0 < (m:ℝ) := (div_pos hs hη).trans hm
  let δ := (b-a)/(m:ℝ)
  have hδ : 0 < δ := div_pos hs hm0
  have hδη : δ < η := by
    apply (div_lt_iff₀ hm0).mpr
    have H := (div_lt_iff₀ hη).mp hm
    simpa [mul_comm] using H
  let z := fun j : ℕ => a+(j:ℝ)*δ
  have hz0 : z 0 = a := by simp [z]
  have hzm : z m = b := by dsimp [z,δ]; field_simp [hm0.ne']
  have hzS (j) : z (j+1) - z j = δ := by dsimp [z]; push_cast; ring
  have hzlt (j) : z j < z (j+1) := by linarith [hzS j]
  have hz₀ (j) : a ≤ z j := le_add_of_nonneg_right (by positivity)
  have hz₁ (j) (hj : j ≤ m) : z j ≤ b := by rw [← hzm]; dsimp [z]; gcongr
  have hsub (j) (hj : j < m) : Set.Icc (z j) (z (j+1)) ⊆ Set.Icc a b := fun _ h =>
    ⟨(hz₀ j).trans h.1,h.2.trans (hz₁ (j+1) (by omega))⟩
  have hxj (j) (hj : j < m) (x) (hx : x ∈ Set.Icc (z j) (z (j+1))) (i : d) :
      |q x i - q (z j) i| ≤ ρ/2 := by
    have H := Hη _ (hsub _ hj hx) _ (hsub _ hj (left_mem_Icc.mpr (hzlt j).le))
      (show dist x (z j) < η by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2,hzS j])
    have HD := (dist_pi_lt_iff (by positivity : 0 < ρ/2)).mp H i
    simpa only [Real.dist_eq] using HD.le
  let lo := fun (j : ℕ) (i : d) => max 0 (q (z j) i-ρ)
  let hi := fun (j : ℕ) (i : d) => q (z j) i+ρ
  have hlo j i : 0 ≤ lo j i := le_max_left ..
  have hhi (j) (hj : j < m) (i) : 0 ≤ hi j i := add_nonneg (hq₀ _ ⟨hz₀ j,hz₁ j hj.le⟩ i) hρ.le
  let f := fun y => clippedBoxMass (q y)
  let E := 2*(Fintype.card d:ℝ)*ρ
  have hfc : ContinuousOn f (Set.Icc a b) := by
    unfold f clippedBoxMass
    apply continuousOn_finset_prod
    intro i hi
    exact continuous_max.comp_continuousOn (continuousOn_const.prodMk
      (continuousOn_const.sub (continuousOn_pi.mp hq i)))
  have hEI : (b-a)*E ≤ ε/4 := by
    dsimp [E,ρ]
    rw [mul_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    have H : 0 ≤ (b-a)*ε := mul_nonneg hs.le hε.le
    linarith only [H]
  have HG (j) (hj : j < m) (x) (hx : x ∈ Set.Icc (z j) (z (j+1))) :
      clippedBoxMass (lo j)-E ≤ f x ∧ f x ≤ clippedBoxMass (hi j)+E := by
    have hn (i) : 0 ≤ q (z j) i := hq₀ _ ⟨hz₀ j,hz₁ j hj.le⟩ i
    have HP (i) : |q (z j) i-lo j i| ≤ ρ := by
      change |q (z j) i-max 0 (q (z j) i-ρ)| ≤ _
      rw [abs_le]
      constructor
      · have HL : max 0 (q (z j) i-ρ) ≤ q (z j) i := max_le (hn i) (by linarith)
        linarith
      · linarith [le_max_right 0 (q (z j) i-ρ)]
    have HB (i) : |hi j i-q (z j) i| ≤ ρ := by dsimp [hi]; rw [add_sub_cancel_left,abs_of_pos hρ]
    have H₁ := clipped_box_mass_lipschitz (hi j) (q x) (hhi j hj) (hq₀ _ (hsub _ hj hx))
      (2*ρ) (fun i => (abs_sub_le _ (q (z j) i) _).trans (by
        linarith [HB i,abs_sub_comm (q (z j) i) (q x i) ▸ hxj j hj x hx i]))
    have H₂ := clipped_box_mass_lipschitz (q x) (lo j) (hq₀ _ (hsub _ hj hx)) (hlo j)
      (2*ρ) (fun i => (abs_sub_le _ (q (z j) i) _).trans (by
        linarith [HP i,hxj j hj x hx i]))
    dsimp [f,E]
    constructor <;> linarith [(abs_le.mp H₁).1,(abs_le.mp H₂).1]
  let SL := ∑ j ∈ range m, δ*clippedBoxMass (hi j)
  let SU := ∑ j ∈ range m, δ*clippedBoxMass (lo j)
  let I := ∫ x in a..b, f x
  have HI : SU-(b-a)*E ≤ I ∧ I ≤ SL+(b-a)*E := by
    have Hint (j) (hj : j < m) : IntervalIntegrable f volume (z j) (z (j+1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (hzlt j).le]
      exact hfc.mono (hsub j hj)
    have H := intervalIntegral.sum_integral_adjacent_intervals Hint
    rw [hz0,hzm] at H
    have HL (j) (hj : j < m) : δ*(clippedBoxMass (lo j)-E) ≤ ∫ x in z j..z (j+1), f x := by
      have HC := intervalIntegral.integral_mono_on (hzlt j).le
        (continuous_const.continuousOn.intervalIntegrable) (Hint j hj)
        (fun x hx => (HG j hj x hx).1)
      simpa only [intervalIntegral.integral_const, hzS, smul_eq_mul] using HC
    have HU (j) (hj : j < m) : (∫ x in z j..z (j+1), f x) ≤ δ*(clippedBoxMass (hi j)+E) := by
      have HC := intervalIntegral.integral_mono_on (hzlt j).le (Hint j hj)
        (continuous_const.continuousOn.intervalIntegrable) (fun x hx => (HG j hj x hx).2)
      simpa only [intervalIntegral.integral_const, hzS, smul_eq_mul] using HC
    have H₁ := sum_le_sum (fun j hj => HL j (mem_range.mp hj))
    have H₂ := sum_le_sum (fun j hj => HU j (mem_range.mp hj))
    rw [H] at H₁ H₂
    have Hspan : (m:ℝ)*(δ*E) = (b-a)*E := by dsimp [δ]; field_simp [hm0.ne']
    simp only [mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Hspan] at H₁
    simp only [mul_add,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,Hspan] at H₂
    exact ⟨H₁,H₂⟩
  have HLimLo := tendsto_finset_sum (range m) (fun j hj =>
    hB _ _ (hz₀ j) (hzlt j) (hz₁ (j+1) (by have := mem_range.mp hj; omega)) (hi j) (hhi j (mem_range.mp hj)))
  have HLimHi := tendsto_finset_sum (range m) (fun j hj =>
    hB _ _ (hz₀ j) (hzlt j) (hz₁ (j+1) (by have := mem_range.mp hj; omega)) (lo j) (hlo j))
  simp only [hzS] at HLimLo HLimHi
  filter_upwards [hQ₀,hQ (ρ/2) (by positivity),
    Metric.tendsto_nhds.mp HLimLo (ε/2) (by positivity),
    Metric.tendsto_nhds.mp HLimHi (ε/2) (by positivity)] with k hQ₀' hQ' hL hU
  have hbnds (j) (hj : j < m) (t : ℕ) (ht : t ∈ naturalSamples (R k) (z j) (z (j+1))) (i : d) :
      lo j i ≤ Q k t i ∧ Q k t i ≤ hi j i := by
    have ht' := (natural_sample_membership (hR k) t).mp ht
    have ht'' : t ∈ naturalSamples (R k) a b := (natural_sample_membership (hR k) t).mpr
      ⟨(hz₀ j).trans ht'.1,ht'.2.trans_le (hz₁ _ (by omega))⟩
    have HL := abs_le.mp (hQ' t ht'' i)
    have HU := abs_le.mp (hxj j hj ((t:ℝ)/R k) ⟨ht'.1,ht'.2.le⟩ i)
    exact ⟨max_le (hQ₀' t ht'' i) (by linarith [HL.1,HU.1]),by dsimp [hi]; linarith [HL.2,HU.2]⟩
  have HB : (fractionalMovingWeakCount (naturalSamples (R k) a b) (X k) (Q k):ℝ)/R k =
      ∑ j ∈ range m, (fractionalMovingWeakCount (naturalSamples (R k) (z j) (z (j+1))) (X k) (Q k):ℝ)/R k := by
    rw [← sum_div]
    have H := natural_moving_counts_subdivide (R k) a δ (hR k) hδ m (X k) (Q k)
    change (fractionalMovingWeakCount (naturalSamples (R k) a (z m)) (X k) (Q k):ℝ) = _ at H
    rw [hzm] at H
    rw [H]
  have HL : (∑ j ∈ range m, (fractionalWeakCount (naturalSamples (R k) (z j) (z (j+1))) (X k) (hi j):ℝ)/R k) ≤
      ∑ j ∈ range m, (fractionalMovingWeakCount (naturalSamples (R k) (z j) (z (j+1))) (X k) (Q k):ℝ)/R k := by
    apply sum_le_sum
    intro j hj
    apply div_le_div_of_nonneg_right _ (hR k).le
    exact_mod_cast (moving_weak_box_squeeze _ _ _ (lo j) (hi j) (hbnds j (mem_range.mp hj))).1
  have HU : (∑ j ∈ range m, (fractionalMovingWeakCount (naturalSamples (R k) (z j) (z (j+1))) (X k) (Q k):ℝ)/R k) ≤
      ∑ j ∈ range m, (fractionalWeakCount (naturalSamples (R k) (z j) (z (j+1))) (X k) (lo j):ℝ)/R k := by
    apply sum_le_sum
    intro j hj
    apply div_le_div_of_nonneg_right _ (hR k).le
    exact_mod_cast (moving_weak_box_squeeze _ _ _ (lo j) (hi j) (hbnds j (mem_range.mp hj))).2
  rw [← HB] at HL HU
  change dist _ SL < ε/2 at hL
  change dist _ SU < ε/2 at hU
  change dist _ I < ε
  rw [Real.dist_eq,abs_lt] at hL hU ⊢
  constructor <;> linarith [HI.1,HI.2,hEI,hL.1,hU.2,HL,HU]

end ErdosT3
