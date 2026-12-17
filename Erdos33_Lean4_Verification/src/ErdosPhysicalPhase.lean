import ErdosPhaseWindow
import ErdosResonance
import SquareResidual
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

def candidateRadicand (p c x : ℝ) : ℝ := x^2+p*x+c

noncomputable def candidateJet1 (p c x : ℝ) : ℝ :=
  (2*x+p)/(2*Real.sqrt (candidateRadicand p c x))

noncomputable def candidateJet2 (p c x : ℝ) : ℝ :=
  (4*c-p^2)/(4*(Real.sqrt (candidateRadicand p c x))^3)

theorem candidate_radical_deriv (p c x : ℝ) (hx : 0 < candidateRadicand p c x) :
    HasDerivAt (fun y => Real.sqrt (candidateRadicand p c y)) (candidateJet1 p c x) x := by
  have H := ((((hasDerivAt_id x).pow 2).add
      ((hasDerivAt_id x).const_mul p)).add_const c)
  simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one] at H
  exact H.sqrt hx.ne'

theorem candidate_jet_deriv (p c x : ℝ) (hx : 0 < candidateRadicand p c x) :
    HasDerivAt (candidateJet1 p c) (candidateJet2 p c x) x := by
  have H := (((hasDerivAt_id x).const_mul 2).add_const p).div
    ((candidate_radical_deriv p c x hx).const_mul 2)
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hx).ne')
  convert H using 1
  simp only [candidateJet1, candidateJet2, id_eq, mul_one]
  have hs := (Real.sqrt_pos.mpr hx).ne'
  have hsq := Real.sq_sqrt hx.le
  field_simp [hs]
  change (Real.sqrt (candidateRadicand p c x))^2 = x^2+p*x+c at hsq
  linear_combination (-32*(Real.sqrt (candidateRadicand p c x))^3) * hsq

noncomputable def candidatePhase {J : ℕ} (p : ℝ) (c w : Fin J → ℝ) (x : ℝ) : ℝ :=
  ∑ l, w l * Real.sqrt (candidateRadicand p (c l) x)

theorem candidate_phase_deriv {J : ℕ} (p : ℝ) (c w : Fin J → ℝ) (x : ℝ)
    (hx : ∀ l, 0 < candidateRadicand p (c l) x) :
    HasDerivAt (candidatePhase p c w) (∑ l, w l * candidateJet1 p (c l) x) x := by
  apply HasDerivAt.sum
  exact fun l _ => (candidate_radical_deriv p (c l) x (hx l)).const_mul (w l)

theorem candidate_phase_second_deriv {J : ℕ} (p : ℝ) (c w : Fin J → ℝ) (x : ℝ)
    (hx : ∀ l, 0 < candidateRadicand p (c l) x) :
    HasDerivAt (deriv (candidatePhase p c w)) (∑ l, w l * candidateJet2 p (c l) x) x := by
  have H : ∀ᶠ y in 𝓝 x, ∀ l, 0 < candidateRadicand p (c l) y := by
    rw [Filter.eventually_all]
    intro l
    have hc : Continuous (candidateRadicand p (c l)) := by unfold candidateRadicand; fun_prop
    exact hc.continuousAt.tendsto (Ioi_mem_nhds (hx l))
  apply HasDerivAt.congr_of_eventuallyEq
    (f := fun y => ∑ l, w l * candidateJet1 p (c l) y)
  · apply HasDerivAt.sum
    exact fun l _ => (candidate_jet_deriv p (c l) x (hx l)).const_mul (w l)
  · exact H.mono fun y hy => (candidate_phase_deriv p c w y hy).deriv

theorem candidate_phase_zero_p {J : ℕ} (c w : Fin J → ℝ) :
    candidatePhase 0 c w = (fun x => shiftedPhase c w (x^2)) := by
  ext x
  simp only [candidatePhase, shiftedPhase, candidateRadicand, zero_mul, add_zero]

theorem candidate_radical_normalization (R p d e t : ℝ) (hR : 0 < R) :
    Real.sqrt (t^2+p*t+d-e) =
      R * Real.sqrt (candidateRadicand (p/R) ((d-e)/R^2) (t/R)) := by
  calc
    _ = Real.sqrt (R^2 * candidateRadicand (p/R) ((d-e)/R^2) (t/R)) := by
      congr 1
      unfold candidateRadicand
      field_simp [hR.ne']
      <;> ring
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]


/-- The arithmetic rounding errors are bounded in the original coordinates,
    and thus vanish after division by the square of the mesh scale. -/
theorem old_block_shift_limit (s : ℝ) (hs : 1 < s) (l : ℕ)
    (u : ℕ → ℝ)
    (hu : Tendsto (fun j => u j/(s^(j+2*l))^2) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ =>
      ((SquareResidual.b s (j+2*l):ℝ) + u j - (SquareResidual.b s j:ℝ)) /
        (s^(j+2*l))^2) atTop (𝓝 (1-(s^(2*l))⁻¹^2)) := by
  let R := fun j : ℕ => (s^(j+2*l))^2
  have hr (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have htR : Tendsto R atTop atTop := by
    have H := tendsto_pow_atTop_atTop_of_one_lt (show 1<s^2 by nlinarith [sq_nonneg (s-1)])
    exact H.comp (tendsto_add_atTop_nat (2*l)) |>.congr
      (fun j => by simp [R, ← pow_mul, Nat.mul_comm])
  have he (k : ℕ) : 0 ≤ (s^k)^2 - (SquareResidual.b s k:ℝ) ∧
      (s^k)^2 - (SquareResidual.b s k:ℝ) ≤ 1 :=
    ⟨sub_nonneg.mpr (SquareResidual.low_b s k),by linarith [SquareResidual.high_b s k]⟩
  have terr (f : ℕ → ℕ) : Tendsto (fun j => ((s^(f j))^2-(SquareResidual.b s (f j):ℝ))/R j)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun j => div_nonneg (he (f j)).1 (hr j).le)
      (Eventually.of_forall fun j => div_le_div_of_nonneg_right (he (f j)).2 (hr j).le)
    simpa [one_div] using tendsto_inv_atTop_zero.comp htR
  have HT := ((terr id).sub (terr (fun j => j+2*l))).add hu
  have H := HT.const_add (1-(s^(2*l))⁻¹^2)
  rw [sub_zero,add_zero,add_zero] at H
  refine H.congr (fun j => ?_)
  dsimp only [R,id_eq]
  have hp : s ≠ 0 := by linarith
  simp only [pow_add]
  field_simp [hp]
  <;> ring

/-- A compact parameter rectangle supplies uniform convergence in the
    sampling point and a common bound for curvature. -/
private theorem candidate_jet_compact {ι : Type*} {L : Filter ι}
    {a b c₀ : ℝ} (ha : 0 ≤ a) (hc₀ : 0 < c₀)
    {p c : ι → ℝ} (hp : Tendsto p L (𝓝 0)) (hc : Tendsto c L (𝓝 c₀))
    (hpn : ∀ᶠ i in L, 0 ≤ p i) (w : ℝ) :
    (∀ ε > 0, ∀ᶠ i in L, ∀ x ∈ Icc a b,
      |w*candidateJet1 (p i) (c i) x-w*candidateJet1 0 c₀ x| ≤ ε) ∧
    (∃ M ≥ 0, ∀ᶠ i in L, ∀ x ∈ Icc a b,
      0 < candidateRadicand (p i) (c i) x ∧ |w*candidateJet2 (p i) (c i) x| ≤ M) := by
  let K := Icc a b ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (c₀/2) (c₀+1))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hpos (z : ℝ × (ℝ × ℝ)) (hz : z ∈ K) :
      0 < candidateRadicand z.2.1 z.2.2 z.1 := by
    have H : 0 ≤ z.1 := ha.trans hz.1.1
    have H' : 0 ≤ z.2.1 := hz.2.1.1
    have hc' : c₀/2 ≤ z.2.2 := hz.2.2.1
    unfold candidateRadicand
    linarith [sq_nonneg z.1, mul_nonneg H' H]
  have hh : ∀ᶠ i in L, ∀ x ∈ Icc a b, (x,p i,c i) ∈ K := by
    rw [Metric.tendsto_nhds] at hp hc
    have hδ : 0 < min (c₀/2) 1 := lt_min (by positivity) zero_lt_one
    filter_upwards [hp 1 zero_lt_one,hc _ hδ,hpn] with i hi hi' hpi x hx
    refine ⟨hx,⟨hpi,?_⟩,⟨?_,?_⟩⟩
    · rw [Real.dist_eq,sub_zero,abs_of_nonneg hpi] at hi
      exact hi.le
    · rw [Real.dist_eq,abs_lt] at hi'
      linarith [min_le_left (c₀/2) (1:ℝ),hi'.1]
    · rw [Real.dist_eq,abs_lt] at hi'
      linarith [min_le_right (c₀/2) (1:ℝ),hi'.2]
  let f := fun z : ℝ × (ℝ × ℝ) => w*candidateJet1 z.2.1 z.2.2 z.1
  let g := fun z : ℝ × (ℝ × ℝ) => w*candidateJet2 z.2.1 z.2.2 z.1
  have hf : ContinuousOn f K := by
    unfold f candidateJet1
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · fun_prop
    · unfold candidateRadicand
      fun_prop
    · exact fun z hz => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos z hz)).ne'
  have hg : ContinuousOn g K := by
    unfold g candidateJet2
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · fun_prop
    · unfold candidateRadicand
      fun_prop
    · exact fun z hz => mul_ne_zero (by norm_num) (pow_ne_zero _ (Real.sqrt_pos.mpr (hpos z hz)).ne')
  refine ⟨?_,?_⟩
  · intro ε hε
    obtain ⟨δ,hδ,HU⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hf) ε hε
    filter_upwards [Metric.tendsto_nhds.mp hp δ hδ,Metric.tendsto_nhds.mp hc δ hδ,hh] with i hi hi' hki x hx
    have hlim : (x,(0:ℝ),c₀) ∈ K := ⟨hx,⟨le_rfl,zero_le_one⟩,⟨by linarith,by linarith⟩⟩
    have HD : dist (x,p i,c i) (x,0,c₀) < δ := by
      rw [Prod.dist_eq,Prod.dist_eq]
      change max (dist x x) (max (dist (p i) 0) (dist (c i) c₀)) < δ
      simp only [dist_self, max_lt_iff]
      exact ⟨hδ,hi,hi'⟩
    have H := HU _ (hki x hx) _ hlim HD
    rw [Real.dist_eq] at H
    exact H.le
  · obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hg
    refine ⟨max 0 M, le_max_left .., ?_⟩
    filter_upwards [hh] with i hi x hx
    have H := hM _ (hi x hx)
    rw [Real.norm_eq_abs] at H
    exact ⟨hpos _ (hi x hx),H.trans (le_max_right ..)⟩


theorem candidate_phase_uniform_second {ι : Type*} {L : Filter ι} {J : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (cs w : Fin J → ℝ) (hcs : ∀ l, 0 < cs l)
    (p : ι → ℝ) (c : ι → Fin J → ℝ)
    (hp : Tendsto p L (𝓝 0)) (hc : ∀ l, Tendsto (fun i => c i l) L (𝓝 (cs l)))
    (hpn : ∀ᶠ i in L, 0 ≤ p i) :
    (∀ ε > 0, ∀ᶠ i in L, ∀ x ∈ Icc a b,
      |deriv (candidatePhase (p i) (c i) w) x - deriv (candidatePhase 0 cs w) x| ≤ ε) ∧
    (∃ M ≥ 0, ∀ᶠ i in L, ∀ x ∈ Icc a b,
       DifferentiableAt ℝ (candidatePhase (p i) (c i) w) x ∧
       DifferentiableAt ℝ (deriv (candidatePhase (p i) (c i) w)) x ∧
       |deriv (deriv (candidatePhase (p i) (c i) w)) x| ≤ M) := by
  have H (l : Fin J) := candidate_jet_compact (b:=b) ha (hcs l) hp (hc l) hpn (w l)
  choose M hM hbound using fun l => (H l).2
  have hef := Filter.eventually_all.mpr hbound
  refine ⟨?_,⟨∑ l, M l,Finset.sum_nonneg (fun l _ => hM l),?_⟩⟩
  · intro ε hε
    let δ := ε/((J:ℝ)+1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have Hε := Filter.eventually_all.mpr (fun l => (H l).1 δ hδ)
    filter_upwards [hef,Hε] with i hi hiε x hx
    rw [(candidate_phase_deriv _ _ _ _ (fun l => (hi l x hx).1)).deriv,
      (candidate_phase_deriv 0 cs w x (fun l => by
        simpa [candidateRadicand] using add_pos_of_nonneg_of_pos (sq_nonneg x) (hcs l))).deriv,
      ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _l : Fin J, δ := Finset.sum_le_sum (fun l _ => hiε l x hx)
      _ = (J:ℝ)*δ := by simp
      _ ≤ ε := by dsimp [δ]; rw [← mul_div_assoc]; apply (div_le_iff₀ (by positivity)).2; linarith
  · filter_upwards [hef] with i hi x hx
    have H₁ := candidate_phase_deriv _ _ w x (fun l => (hi l x hx).1)
    have H₂ := candidate_phase_second_deriv _ _ w x (fun l => (hi l x hx).1)
    refine ⟨H₁.differentiableAt,H₂.differentiableAt,?_⟩
    rw [H₂.deriv]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => (hi l x hx).2)

/-- A finite real linear combination of scaled candidate square roots
    obeys the checked local Fourier bound on any nonresonant interval. -/
theorem candidate_phase_local_fourier_bound {ι : Type*} {L : Filter ι} {J : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (cs w : Fin J → ℝ) (hcs : ∀ l, 0 < cs l)
    (p : ι → ℝ) (c : ι → Fin J → ℝ)
    (hp : Tendsto p L (𝓝 0)) (hc : ∀ l, Tendsto (fun i => c i l) L (𝓝 (cs l)))
    (hpn : ∀ᶠ i in L, 0 ≤ p i)
    (hres : ∀ x ∈ Icc a b, ∀ z : ℤ, deriv (candidatePhase 0 cs w) x ≠ z) :
    ∃ B : ℝ, ∀ᶠ i in L, ∀ (x h : ℝ) (N : ℕ), 0 < h → a ≤ x → x+(N+1:ℕ)*h ≤ b →
      ‖∑ j ∈ range (N+1), phasor
        (2*Real.pi*(candidatePhase (p i) (c i) w (x+j*h)/h))‖ ≤ B := by
  obtain ⟨HU,M,hM,HM⟩ := candidate_phase_uniform_second ha cs w hcs p c hp hc hpn
  have HC : ContinuousOn (deriv (candidatePhase 0 cs w)) (Icc a b) := by
    intro x hx
    have H := candidate_phase_second_deriv 0 cs w x (fun l => by
      simpa [candidateRadicand] using add_pos_of_nonneg_of_pos (sq_nonneg x) (hcs l))
    exact H.differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨ε,hε,B,HB⟩ := one_interval_mesh_sum_robust_second_bound
    (deriv (candidatePhase 0 cs w)) a b M hab hM HC hres
  refine ⟨B,?_⟩
  filter_upwards [HU ε hε,HM] with i hi hiM
  exact HB _ (fun x hx => (hiM x hx).1) (fun x hx => (hiM x hx).2.1)
    (fun x hx => (hiM x hx).2.2) hi


theorem physical_old_block_shift_limit (s : ℝ) (hs : 1 < s) (l : ℕ)
    (u : ℕ → ℝ) (hu : Tendsto (fun k => u k/(s^k)^2) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ =>
      ((SquareResidual.b s k:ℝ) + u k - (SquareResidual.b s (k-2*l):ℝ)) /
        (s^k)^2) atTop (𝓝 (1-(s^(2*l))⁻¹^2)) := by
  have H := old_block_shift_limit s hs l (fun j => u (j+2*l))
    (hu.comp (tendsto_add_atTop_nat (2*l)))
  have HH := H.comp (tendsto_sub_atTop_nat (2*l))
  apply HH.congr'
  filter_upwards [eventually_ge_atTop (2*l)] with k hk
  dsimp only [Function.comp_apply]
  rw [Nat.sub_add_cancel hk]

noncomputable def pastOffset (s : ℝ) (l : ℕ) : ℝ := 1-(s^(2*(l+1)))⁻¹^2

theorem past_offset_positive (s : ℝ) (hs : 1 < s) (l : ℕ) : 0 < pastOffset s l := by
  have h : 1 < s^(2*(l+1)) := one_lt_pow₀ hs (by omega)
  have he := inv_lt_one_of_one_lt₀ h
  have he' : (0:ℝ) ≤ (s^(2*(l+1)))⁻¹ := inv_nonneg.mpr (by linarith)
  unfold pastOffset
  rw [sub_pos, sq_lt_one_iff_abs_lt_one, abs_of_nonneg he']
  exact he

theorem past_offset_injective (s : ℝ) (hs : 1 < s) : Function.Injective (pastOffset s) := by
  intro l m h
  have hs0 : 0 < s := by linarith
  have hsₗ : 0 < s^(2*(l+1)) := pow_pos hs0 _
  have hsₘ : 0 < s^(2*(m+1)) := pow_pos hs0 _
  have H : (s^(2*(l+1)))⁻¹^2 = (s^(2*(m+1)))⁻¹^2 := by
    unfold pastOffset at h
    linarith
  have HI : (s^(2*(l+1)))⁻¹ = (s^(2*(m+1)))⁻¹ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with he|he
    · exact he
    · linarith [inv_pos.mpr hsₗ,inv_pos.mpr hsₘ]
  have HE := inv_injective HI
  rcases lt_trichotomy l m with hl|hl|hl
  · have Hlt := pow_lt_pow_right₀ hs (show 2*(l+1)<2*(m+1) by omega)
    exact (ne_of_lt Hlt HE).elim
  · exact hl
  · have Hlt := pow_lt_pow_right₀ hs (show 2*(m+1)<2*(l+1) by omega)
    exact (ne_of_lt Hlt HE.symm).elim

noncomputable def physicalCandidatePhase {J : ℕ} (s : ℝ) (k : ℕ) (p u : ℝ)
    (w : Fin J → ℝ) (t : ℝ) : ℝ :=
  ∑ l, w l * Real.sqrt (t^2+p*t+(SquareResidual.b s k:ℝ)+u-SquareResidual.b s (k-2*(l.val+1)))

theorem physical_candidate_normalization {J : ℕ} (s : ℝ) (hs : 1 < s) (k : ℕ)
    (p u : ℝ) (w : Fin J → ℝ) (t : ℝ) :
    physicalCandidatePhase s k p u w t =
      s^k * candidatePhase (p/s^k)
        (fun l : Fin J => ((SquareResidual.b s k:ℝ)+u-SquareResidual.b s (k-2*(l.val+1)))/(s^k)^2)
        w (t/s^k) := by
  unfold physicalCandidatePhase candidatePhase
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [show t^2+p*t+(SquareResidual.b s k:ℝ)+u-SquareResidual.b s (k-2*(l.val+1)) =
    t^2+p*t+((SquareResidual.b s k:ℝ)+u)-SquareResidual.b s (k-2*(l.val+1)) by ring,
    candidate_radical_normalization (s^k) p _ _ t (pow_pos (by linarith) k)]
  ring

theorem physical_candidate_finite_resonances {J : ℕ} (s : ℝ) (hs : 1 < s)
    (w : Fin J → ℝ) (hw : w ≠ 0) {a b : ℝ} (ha : 0 < a) :
    {x ∈ Icc a b | ∃ z : ℤ, deriv (candidatePhase 0 (fun l : Fin J => pastOffset s l.val) w) x = z}.Finite := by
  refine candidate_phase_zero_p _ _ ▸ ?_
  exact quadratic_phase_finite_integer_resonances _ _ a b ha
    ((past_offset_injective s hs).comp Fin.val_injective) (fun l => past_offset_positive s hs l.val) hw

/-- Bounded unnormalised parity terms and subquadratic displacements
    give bounded Fourier sums on any compact positive nonresonant interval.
    The integer samples and the actual rounded block origins appear in the conclusion. -/
theorem physical_candidate_local_fourier_bound {J : ℕ} (s : ℝ) (hs : 1 < s)
    (w : Fin J → ℝ) (p u : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hu : Tendsto (fun k => u k/(s^k)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hres : ∀ x ∈ Icc a b, ∀ z : ℤ,
      deriv (candidatePhase 0 (fun l : Fin J => pastOffset s l.val) w) x ≠ z) :
    ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ (t : ℝ) (N : ℕ),
      a ≤ t/s^k → (t+(N+1:ℕ))/s^k ≤ b →
      ‖∑ j ∈ range (N+1), phasor
        (2*Real.pi*physicalCandidatePhase s k (p k) (u k) w (t+j))‖ ≤ B := by
  have hR (k : ℕ) : 0 < s^k := pow_pos (by linarith) _
  have hpn (k : ℕ) : 0 ≤ p k/s^k := div_nonneg (hp k).1 (hR k).le
  have hpl : Tendsto (fun k => p k/s^k) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall hpn)
      (Eventually.of_forall fun k => div_le_div_of_nonneg_right (hp k).2 (hR k).le)
    simpa [one_div] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hs)
  let c := fun k (l : Fin J) => ((SquareResidual.b s k:ℝ)+u k-SquareResidual.b s (k-2*(l.val+1)))/(s^k)^2
  obtain ⟨B,hB⟩ := candidate_phase_local_fourier_bound ha.le hab
    (fun l : Fin J => pastOffset s l.val) w (fun l => past_offset_positive s hs l.val)
    (fun k => p k/s^k) c hpl
    (fun l => physical_old_block_shift_limit s hs (l.val+1) u hu) (Eventually.of_forall hpn) hres
  refine ⟨B,?_⟩
  filter_upwards [hB] with k hk t N ht hN
  have hH := hk (t/s^k) (1/s^k) N (by positivity) ht (by
    convert hN using 1
    ring)
  convert hH using 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [physical_candidate_normalization s hs k]
  congr 1
  rw [show (t/s^k+(j:ℝ)*(1/s^k))=(t+j)/s^k by ring]
  dsimp only [c]
  simp only [div_div_eq_mul_div, mul_one, div_one]
  ring

end ErdosT3
