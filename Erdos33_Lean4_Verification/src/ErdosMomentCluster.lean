import ErdosMomentUniform

namespace ErdosT3

open Filter Set
open scoped Topology

private theorem scale_upper_exists {s : ℝ} (hs : 1 < s) (X : ℕ) :
    ∃ k : ℕ, (X:ℝ) < 4*(s^(k+1))^2 := by
  have H := (tendsto_pow_atTop_atTop_of_one_lt hs).comp
    (tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono
      (show ∀ k : ℕ, n ≤ k → n ≤ k+1 by omega)))
  obtain ⟨k,hk⟩ := (tendsto_atTop.mp H (max 1 (X:ℝ))).exists
  have h₁ : 1 ≤ s^(k+1) := (le_max_left _ _).trans hk
  have hX : (X:ℝ) ≤ s^(k+1) := (le_max_right _ _).trans hk
  exact ⟨k,by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ s^(k+1) by positivity)]⟩

noncomputable def lowerPhaseIndex {s : ℝ} (hs : 1 < s) (X : ℕ) : ℕ :=
  Nat.find (scale_upper_exists hs X)

theorem lower_phase_atTop {s : ℝ} (hs : 1 < s) :
    Tendsto (lowerPhaseIndex hs) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop ⌈4*(s^(N+1))^2⌉₊] with X hX
  have hXL : 4*(s^(N+1))^2 ≤ (X:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hX)
  have hU : (X:ℝ) < 4*(s^(lowerPhaseIndex hs X+1))^2 :=
    Nat.find_spec (scale_upper_exists hs X)
  by_contra! h
  have hP : s^(lowerPhaseIndex hs X+1) ≤ s^(N+1) :=
    pow_le_pow_right₀ hs.le (by omega)
  nlinarith only [hXL, hU, pow_le_pow_left₀ (show 0 ≤ s^(lowerPhaseIndex hs X+1) by
    exact pow_nonneg (by linarith) _) hP 2]

theorem arbitrary_cut_phase {s : ℝ} (hs : 1 < s) (X : ℕ) (hX : 4 ≤ X) :
    let k := lowerPhaseIndex hs X
    let u := cutPhase s X k
    u ∈ Icc 1 s ∧ momentCut s (fun _ => u) k = X := by
  let k := lowerPhaseIndex hs X
  have hR : 0 < s^k := pow_pos (by linarith) _
  have hD : 0 < 4*(s^k)^2 := by positivity
  have hU : (X:ℝ) < 4*(s^(k+1))^2 := Nat.find_spec (scale_upper_exists hs X)
  have hL : 4*(s^k)^2 ≤ (X:ℝ) := by
    by_cases h : k = 0
    · simpa [h] using (show (4:ℝ) ≤ (X:ℝ) by exact_mod_cast hX)
    · have hnot := Nat.find_min (scale_upper_exists hs X) (m:=k-1) (by omega : k-1<k)
      exact le_of_not_gt (by simpa only [show k-1+1=k by omega] using hnot)
  have hL' : 1 ≤ (X:ℝ)/(4*(s^k)^2) := (le_div_iff₀ hD).2 (by simpa using hL)
  have hU' : (X:ℝ)/(4*(s^k)^2) ≤ s^2 := (div_le_iff₀ hD).2 (by
    rw [pow_succ] at hU
    exact hU.le.trans_eq (by ring))
  change cutPhase s X k ∈ Icc 1 s ∧ momentCut s (fun _ => cutPhase s X k) k = X
  refine ⟨⟨by unfold cutPhase; simpa using Real.sqrt_le_sqrt hL',
    by unfold cutPhase; simpa [Real.sqrt_sq (show 0 ≤ s by linarith)] using Real.sqrt_le_sqrt hU'⟩,?_⟩
  unfold momentCut cutPhase
  rw [Real.sq_sqrt (by positivity)]
  have he : 4*((X:ℝ)/(4*(s^k)^2))*(s^k)^2 = (X:ℝ) := by field_simp; ring
  rw [he, Nat.floor_natCast]

/-- Every subsequential limit of the physical ratio comes from a phase,
    and conversely every value of the profile is realized by diverging cuts. -/
theorem first_moment_cluster_exact (s : ℝ) (hs : 4/3 ≤ s) (L : ℝ) :
    (∃ X : ℕ → ℕ, Tendsto X atTop atTop ∧
      Tendsto (fun n => residualMoment s (X n)/(X n:ℝ)) atTop (𝓝 L)) ↔
      L ∈ momentProfile s '' Icc 1 s := by
  have hs₁ : 1 < s := by linarith
  constructor
  · rintro ⟨X,hX,hL⟩
    let k := lowerPhaseIndex hs₁ ∘ X
    let u := fun n => cutPhase s (X n) (k n)
    have hK : Tendsto k atTop atTop := (lower_phase_atTop hs₁).comp hX
    have H : ∀ᶠ n in atTop, u n ∈ Icc 1 s ∧
        momentCut s (fun _ => u n) (k n) = X n :=
      (hX.eventually (eventually_ge_atTop 4)).mono
        (fun n hn => arbitrary_cut_phase hs₁ (X n) hn)
    obtain ⟨z,hz,r,hr,huz⟩ := isCompact_Icc.tendsto_subseq' (H.mono (fun _ h => h.1)).frequently
    have hUz := (hr.tendsto_atTop.eventually H).mono (fun _ h => h.1)
    have hP : Tendsto (fun n => momentProfile s (u (r n))) atTop (𝓝 (momentProfile s z)) :=
      ((moment_profile_analytic hs₁).2.1 z hz).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨huz,hUz⟩)
    have hLL := hL.comp hr.tendsto_atTop
    have hD := hP.dist hLL
    have hd0 : Tendsto (fun n => dist (momentProfile s (u (r n)))
      (residualMoment s (X (r n))/(X (r n):ℝ))) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have U := (Metric.tendstoUniformlyOn_iff.mp
        (residual_first_moment_uniform s hs) ε hε)
      filter_upwards [(hK.comp hr.tendsto_atTop).eventually U,
        hr.tendsto_atTop.eventually H] with n hn h
      simpa only [Real.dist_eq, Function.comp_apply, sub_zero, abs_abs, h.2] using hn _ h.1
    have he := tendsto_nhds_unique hD hd0
    exact ⟨z,hz,dist_eq_zero.mp he⟩
  · rintro ⟨z,hz,rfl⟩
    have H := Eventually.of_forall (f := atTop) (fun _ : ℕ => hz)
    exact ⟨momentCut s (fun _ => z), moment_cut_growth s hs _ H,
      residual_first_moment_profile s hs _ z hz tendsto_const_nhds H⟩

end ErdosT3
