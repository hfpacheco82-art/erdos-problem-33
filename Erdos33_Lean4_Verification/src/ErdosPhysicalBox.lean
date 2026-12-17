import ErdosFourierGrid
import ErdosFourierCounting

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators ENNReal Topology

noncomputable def naturalSamples (R a b : ℝ) : Finset ℕ :=
  Finset.Ico ⌈a*R⌉₊ ⌈b*R⌉₊

theorem natural_samples_eq_slice (R a b : ℝ) (hR : 0 < R) :
    naturalSamples R a b = meshSlice ⌈b*R⌉₊ (fun j => (j:ℝ)*(1/R)) a b := by
  ext j
  rw [mem_meshSlice]
  simp only [naturalSamples, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil,
    mul_one_div, le_div_iff₀ hR, div_lt_iff₀ hR]
  tauto

theorem natural_samples_mass_error (R a b : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hab : a ≤ b) :
    |((naturalSamples R a b).card:ℝ)/R-(b-a)| ≤ 1/R := by
  have H := Nat.ceil_mono (mul_le_mul_of_nonneg_right hab hR.le)
  unfold naturalSamples
  rw [Nat.card_Ico,Nat.cast_sub H]
  have Hₐ := Nat.le_ceil (a*R)
  have Hᵦ := Nat.le_ceil (b*R)
  have Hₐ' := Nat.ceil_lt_add_one (mul_nonneg ha hR.le)
  have Hᵦ' := Nat.ceil_lt_add_one (mul_nonneg (ha.trans hab) hR.le)
  rw [abs_le]
  constructor
  · apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hR).2
    rw [add_mul, neg_mul, div_mul_cancel₀ _ hR.ne']
    linarith only [Hₐ',Hᵦ]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hR).2
    rw [add_mul, div_mul_cancel₀ _ hR.ne']
    linarith only [Hₐ,Hᵦ']


theorem physical_samples_mass (s : ℝ) (hs : 1 < s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun k : ℕ => ((naturalSamples (s^k) a b).card:ℝ)/s^k) atTop (𝓝 (b-a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have H : Tendsto (fun k : ℕ => 1/s^k) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hs)
  filter_upwards [Metric.tendsto_nhds.mp H ε hε] with k hk
  have hR : 0 < s^k := pow_pos (by linarith) _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (one_div_pos.mpr hR).le] at hk
  rw [Real.dist_eq]
  exact (natural_samples_mass_error _ _ _ hR ha hab).trans_lt hk

theorem physical_candidate_normalized_fourier {J : ℕ} (s : ℝ) (hs : 1 < s)
    (w : Fin J → ℝ) (hw : w ≠ 0) (p u : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (hu : Tendsto (fun k => u k/(s^k)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun k : ℕ => ((naturalSamples (s^k) a b).card:ℝ)⁻¹ •
      ∑ j ∈ naturalSamples (s^k) a b, phasor
        (2*Real.pi*physicalCandidatePhase s k (p k) (u k) w j)) atTop (𝓝 0) := by
  let S := fun k : ℕ => naturalSamples (s^k) a b
  let F := fun (k : ℕ) (j : ℕ) => phasor
    (2*Real.pi*physicalCandidatePhase s k (p k) (u k) w j)
  have hR (k : ℕ) : 0 < s^k := pow_pos (by linarith) _
  have H : Tendsto (fun k => (1/s^k:ℝ) • ∑ j ∈ S k, F k j) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [physical_candidate_fourier_cancellation s hs w hw p u hp hu ha hab
      (ε/2) (by positivity)] with k Hk
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs,abs_of_nonneg (one_div_pos.mpr (hR k)).le]
    apply lt_of_le_of_lt _ (show ε/2<ε by linarith)
    have HH := Hk 0 ⌈b*s^k⌉₊
    dsimp [S]
    rw [natural_samples_eq_slice (s^k) a b (hR k)]
    simpa only [zero_div,zero_add,F] using HH
  have HC := (physical_samples_mass s hs ha.le hab.le).inv₀ (sub_pos.mpr hab).ne'
  have HH := HC.smul H
  rw [smul_zero] at HH
  apply HH.congr
  intro k
  rw [smul_smul]
  congr 1
  dsimp only [S]
  rw [div_eq_mul_inv, mul_inv, inv_inv, one_div, mul_assoc, mul_inv_cancel₀ (hR k).ne',mul_one]

/-- Fixed-dimensional joint counts on the natural candidate grid. This
    concerns fixed coordinate thresholds and finitely many old blocks. -/
theorem physical_candidate_box_tendsto {J : ℕ} (s : ℝ) (hs : 1 < s)
    (p u : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (hu : Tendsto (fun k => u k/(s^k)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (q : Fin J → ℝ) (hq : ∀ l, 0 ≤ q l) :
    Tendsto (fun k : ℕ =>
      ((naturalSamples (s^k) a b).card:ℝ≥0∞)⁻¹ *
        (fractionalBoxCount (naturalSamples (s^k) a b)
          (fun (t : ℕ) (l : Fin J) => Real.sqrt
            ((t:ℝ)^2+p k*t+(SquareResidual.b s k:ℝ)+u k-SquareResidual.b s (k-2*(l.val+1)))) q:ℝ≥0∞))
      atTop (𝓝 (∏ l, ENNReal.ofReal (1-q l))) := by
  let S := fun k : ℕ => naturalSamples (s^k) a b
  let S' := fun k : ℕ => if (S k).Nonempty then S k else {0}
  let X := fun (k t : ℕ) (l : Fin J) => Real.sqrt
    ((t:ℝ)^2+p k*t+(SquareResidual.b s k:ℝ)+u k-SquareResidual.b s (k-2*(l.val+1)))
  have hS' (k : ℕ) : (S' k).Nonempty := by
    dsimp [S']
    split <;> simp_all
  have hS : ∀ᶠ k in atTop, S k = S' k := by
    have H := (tendsto_order.mp (physical_samples_mass s hs ha.le hab.le)).1 0 (sub_pos.mpr hab)
    filter_upwards [H] with k hk
    have hk' : (S k).Nonempty := Finset.card_pos.mp (by
      have hh := (div_pos_iff.mp hk)
      rcases hh with hh|hh
      · exact_mod_cast hh.1
      · have : 0 < s^k := pow_pos (by linarith) _
        linarith [hh.2])
    exact (if_pos hk').symm
  have H (m : Fin J → ℤ) (hm : m ≠ 0) :
      Tendsto (fun k => ((S' k).card:ℝ)⁻¹ •
        ∑ t ∈ S' k, phasor (2*Real.pi*(∑ l, (m l:ℝ)*X k t l))) atTop (𝓝 0) := by
    have hw : (fun l : Fin J => (m l:ℝ)) ≠ 0 := by
      intro h
      apply hm
      ext l
      have H := congrFun h l
      simp only [Pi.zero_apply] at H ⊢
      exact_mod_cast H
    have HF := physical_candidate_normalized_fourier s hs _ hw p u hp hu ha hab
    apply HF.congr'
    exact hS.mono fun k he => by
      change ((S k).card:ℝ)⁻¹ •
        (∑ t ∈ S k, phasor (2*Real.pi*(∑ l, (m l:ℝ)*X k t l))) = _
      rw [he]
  have HH := empirical_phase_box_tendsto atTop S' hS' X q hq H
  apply HH.congr'
  exact hS.mono fun k hk => by
    change ((S' k).card:ℝ≥0∞)⁻¹ * (fractionalBoxCount (S' k) (X k) q:ℝ≥0∞) =
      ((S k).card:ℝ≥0∞)⁻¹ * (fractionalBoxCount (S k) (X k) q:ℝ≥0∞)
    rw [hk]


/-- Uniform in parity coefficients and displacements bounded by any
    nonnegative subquadratic envelope, not merely along a prescribed sequence. -/
theorem physical_candidate_box_uniform {J : ℕ} (s : ℝ) (hs : 1 < s)
    (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k)
    (hUt : Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (q : Fin J → ℝ) (hq : ∀ l, 0 ≤ q l)
    (V : Set ℝ≥0∞) (hV : V ∈ 𝓝 (∏ l, ENNReal.ofReal (1-q l))) :
    ∀ᶠ k : ℕ in atTop, ∀ p u : ℝ, 0 ≤ p → p ≤ 1 → |u| ≤ U k →
      ((naturalSamples (s^k) a b).card:ℝ≥0∞)⁻¹ *
        (fractionalBoxCount (naturalSamples (s^k) a b)
          (fun (t : ℕ) (l : Fin J) => Real.sqrt
            ((t:ℝ)^2+p*t+(SquareResidual.b s k:ℝ)+u-SquareResidual.b s (k-2*(l.val+1)))) q:ℝ≥0∞) ∈ V := by
  classical
  let Good := fun (k : ℕ) (p u : ℝ) =>
    ((naturalSamples (s^k) a b).card:ℝ≥0∞)⁻¹ *
      (fractionalBoxCount (naturalSamples (s^k) a b)
        (fun (t : ℕ) (l : Fin J) => Real.sqrt
          ((t:ℝ)^2+p*t+(SquareResidual.b s k:ℝ)+u-SquareResidual.b s (k-2*(l.val+1)))) q:ℝ≥0∞) ∈ V
  change ∀ᶠ k : ℕ in atTop, ∀ p u : ℝ, 0 ≤ p → p ≤ 1 → |u| ≤ U k → Good k p u
  let Bad := fun k : ℕ => ∃ p u : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ |u| ≤ U k ∧ ¬ Good k p u
  have Hchoice (k : ℕ) : ∃ p u : ℝ, (0 ≤ p ∧ p ≤ 1) ∧ |u| ≤ U k ∧ (Bad k → ¬Good k p u) := by
    by_cases H : Bad k
    · obtain ⟨p,u,hp,hp',hu,hh⟩ := H
      exact ⟨p,u,⟨hp,hp'⟩,hu,fun _ => hh⟩
    · exact ⟨0,0,⟨le_rfl,zero_le_one⟩,by simpa using hU k,fun h => (H h).elim⟩
  choose p u hp hu hh using Hchoice
  have Hu : Tendsto (fun k => u k/(s^k)^2) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hUt ε hε] with k hk
    have Hpos : 0 < (s^k)^2 := sq_pos_of_pos (pow_pos (by linarith) k)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (hU k) Hpos.le)] at hk
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg Hpos.le]
    exact (div_le_div_of_nonneg_right (hu k) Hpos.le).trans_lt hk
  have HG : ∀ᶠ k in atTop, Good k (p k) (u k) :=
    physical_candidate_box_tendsto s hs p u hp Hu ha hab q hq hV
  filter_upwards [HG] with k hk p' u' hp₀ hp₁ hu'
  by_contra hn
  exact hh k ⟨p',u',hp₀,hp₁,hu',hn⟩ hk

theorem linear_envelope_subquadratic (s C : ℝ) (hs : 1 < s) :
    Tendsto (fun k : ℕ => C*s^k/(s^k)^2) atTop (𝓝 0) := by
  have H : Tendsto (fun k : ℕ => C*(s^k)⁻¹) atTop (𝓝 (C*0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hs)).const_mul C
  rw [mul_zero] at H
  refine H.congr fun k => ?_
  have hR : s^k ≠ 0 := (pow_pos (show 0<s by linarith) k).ne'
  field_simp [hR]
  ring

end ErdosT3
