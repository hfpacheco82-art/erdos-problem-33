import ErdosFourierGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

set_option maxHeartbeats 600000

theorem small_phasor_gap (x : ℝ) (hx : |x| ≤ 1/4) :
    4*|x| ≤ ‖1-phasor (2*Real.pi*x)‖ := by
  have H := Complex.abs_im_le_norm (1-phasor (2*Real.pi*x))
  have HE : (1-phasor (2*Real.pi*x)).im = -Real.sin (2*Real.pi*x) := by
    simp [phasor,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  rw [HE,abs_neg] at H
  apply le_trans _ H
  have hpi : 0 < Real.pi := Real.pi_pos
  have E : |2*Real.pi*x| = 2*Real.pi*|x| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  have L := Real.mul_abs_le_abs_sin (x := 2*Real.pi*x) (by
    rw [E]
    linarith [mul_le_mul_of_nonneg_left hx (show 0≤2*Real.pi by positivity)])
  rwa [E, show 2/Real.pi*(2*Real.pi*|x|) = 4*|x| by field_simp [Real.pi_ne_zero] <;> ring] at L

/-- On a mesh of width e², a phase with amplitude 1/e can be sampled
    discretely with a bound of order 1/e wherever its slope avoids zero. -/
theorem one_interval_target_fourier_bound (G : ℝ → ℝ) (a b M c C e : ℝ)
    (hM : 0 ≤ M) (hc : 0 < c) (he : 0 < e) (hsmall : e*C ≤ 1/4)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ G t)
    (hdd : ∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv G) t)
    (hcurv : ∀ t ∈ Icc a b, |deriv (deriv G) t| ≤ M)
    (hslope : ∀ t ∈ Icc a b, c ≤ |deriv G t| ∧ |deriv G t| ≤ C)
    (x : ℝ) (N : ℕ) (hax : a ≤ x) (hxb : x+(N+1:ℕ)*e^2 ≤ b) :
    e * ‖∑ j ∈ range (N+1), phasor (2*Real.pi*(G (x+j*e^2)/e))‖ ≤
      2*(4*c)⁻¹ + 4*Real.pi*M*(b-a)/(4*c)^2 := by
  let F := fun t => e*G t
  have hf (t) (ht : t ∈ Icc a b) : HasDerivAt F (e*deriv G t) t :=
    (hd t ht).hasDerivAt.const_mul e
  have Hlip := derivative_lipschitz_of_second_bound G a b M hM hdd hcurv
  have HF : ∀ t ∈ Icc a b, ∀ z ∈ Icc a b, |deriv F t-deriv F z| ≤ (e*M)*|t-z| := by
    intro t ht z hz
    rw [(hf t ht).deriv,(hf z hz).deriv,← mul_sub,abs_mul,abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left (Hlip t ht z hz) he.le).trans_eq (by ring)
  have HG : ∀ t ∈ Icc a b, 4*c*e ≤ ‖1-phasor (2*Real.pi*deriv F t)‖ := by
    intro t ht
    rw [(hf t ht).deriv]
    have H := hslope t ht
    have Hsmall : |e*deriv G t| ≤ 1/4 := by
      rw [abs_mul,abs_of_pos he]
      exact (mul_le_mul_of_nonneg_left H.2 he.le).trans hsmall
    apply le_trans _ (small_phasor_gap _ Hsmall)
    rw [abs_mul,abs_of_pos he]
    calc
      _ = 4*(e*c) := by ring
      _ ≤ _ := by gcongr; exact H.1
  have H := one_interval_mesh_sum_bounded_curvature F a b (e*M) (4*c*e)
    (mul_nonneg he.le hM) (by positivity) (fun t ht => (hf t ht).differentiableAt) HF HG
    x (e^2) N (sq_pos_of_pos he) hax hxb
  have HH := mul_le_mul_of_nonneg_left H he.le
  have EQ : e*(2*(4*c*e)⁻¹+4*Real.pi*(e*M)*(b-a)/(4*c*e)^2) =
      2*(4*c)⁻¹ + 4*Real.pi*M*(b-a)/(4*c)^2 := by
    field_simp [ne_of_gt hc,ne_of_gt he]
    <;> ring
  rw [EQ] at HH
  convert HH using 3
  apply sum_congr rfl
  intro j hj
  dsimp only [F]
  rw [show e*G (x+(j:ℝ)*e^2)/e^2 = G (x+(j:ℝ)*e^2)/e by
    field_simp [he.ne']; ring]


theorem finite_exception_mesh_cancellation {ι : Type*} {L : Filter ι}
    (a b : ℝ) (hab : a < b) (S : Finset ℝ)
    (h : ι → ℝ) (hh : ∀ i, 0 < h i)
    (F : ι → ℝ → ℕ → ℝ)
    (Hlocal : ∀ A B, a ≤ A → A < B → B ≤ b →
      (∀ r ∈ S, r ∉ Icc A B) →
      ∀ ε > 0, ∀ᶠ i in L, ∀ x N,
        h i*‖∑ j ∈ meshSlice N (fun j => x+j*h i) A B, phasor (F i x j)‖ ≤ ε)
    (h0 : Tendsto h L (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ i in L, ∀ x N,
      h i*‖∑ j ∈ meshSlice N (fun j => x+j*h i) a b, phasor (F i x j)‖ ≤ ε := by
  classical
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (6*(S.card:ℝ)*(b-a)/ε))
  have hm0 : 0 < (m:ℝ) := (le_max_left ..).trans_lt hm
  let δ := (b-a)/(m:ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) hm0
  have heq : a+m*δ = b := by dsimp [δ]; field_simp [hm0.ne']
  let bad := resonantBins m a δ S
  have hbad : bad ⊆ range m := Finset.filter_subset _ _
  have hbadSmall : δ*(bad.card:ℝ) < ε/2 := by
    apply (mul_le_mul_of_nonneg_left (resonant_bins_card_bound m a δ hδ S) hδ.le).trans_lt
    have H := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hm)
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hm0).mpr
    nlinarith only [H]
  let τ := ε/(2*(m:ℝ))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have ht := Metric.tendsto_nhds.mp h0 τ hτ
  have H (j : Fin m) : ∀ᶠ i in L, ∀ x N,
      h i * ‖∑ k ∈ meshSlice N (fun k => x+k*h i) (a+(j.val:ℝ)*δ) (a+(j.val+1:ℕ)*δ),
        phasor (F i x k)‖ ≤ τ + (if j.val ∈ bad then δ else 0) := by
    have hupper : a+(j.val+1:ℕ)*δ ≤ b := by
      rw [← heq]
      gcongr
      exact j.isLt
    have hlower : a ≤ a+(j.val:ℝ)*δ := le_add_of_nonneg_right (by positivity)
    have hspan : (a+(j.val+1:ℕ)*δ)-(a+(j.val:ℝ)*δ) = δ := by push_cast; ring
    have hab' : a+(j.val:ℝ)*δ < a+(j.val+1:ℕ)*δ := by linarith
    by_cases hj : j.val ∈ bad
    · filter_upwards [ht] with i hi x N
      rw [if_pos hj]
      have HH := mesh_slice_phasor_bound N x (h i) _ _ (hh i) hab'.le (F i x)
      rw [hspan] at HH
      rw [Real.dist_eq,sub_zero,abs_of_pos (hh i)] at hi
      linarith
    · have hnot : ∀ r ∈ S, r ∉ Icc (a+(j.val:ℝ)*δ) (a+(j.val+1:ℕ)*δ) := by
        intro r hr hr'
        apply hj
        exact Finset.mem_filter.mpr ⟨mem_range.mpr j.isLt, r, hr, hr'.1, hr'.2⟩
      simpa only [if_neg hj,add_zero] using Hlocal _ _ hlower hab' hupper hnot τ hτ
  filter_upwards [eventually_all.mpr H] with i hi x N
  have HH := mesh_subdivision_bound m N (fun k => x+k*h i) a δ (h i) (τ/h i)
    hδ (hh i).le bad hbad (fun k => phasor (F i x k)) (fun j hj => by
      rw [mul_div_cancel₀ _ (hh i).ne']
      exact hi ⟨j,mem_range.mp hj⟩ x N)
  rw [heq,mul_div_cancel₀ _ (hh i).ne'] at HH
  have HG : (m:ℝ)*τ = ε/2 := by dsimp [τ]; field_simp [hm0.ne']; ring
  rw [HG] at HH
  exact HH.trans (by linarith)

theorem shifted_phase_finite_stationary {J : ℕ} (a b : ℝ) (ha : 0 < a)
    (c w : Fin J → ℝ) (hc : ∀ l, 0 < c l) (hci : Function.Injective c) (hw : w ≠ 0) :
    {x ∈ Icc a b | deriv (shiftedPhase c w) x = 0}.Finite := by
  have hpos (x : ℝ) (hx : x ∈ Icc a b) (l : Fin J) : 0 < x+c l := by
    linarith [ha,hx.1,hc l]
  have H (x : ℝ) (hx : x ∈ Icc a b) := shifted_phase_analytic c w x (hpos x hx)
  apply analytic_level_finite_on_compact isCompact_Icc (fun x hx => (H x hx).deriv)
  intro x hx he
  obtain ⟨d,hd⟩ := (eventually_deriv_const_iff_affine (H x hx)).mp he
  apply shifted_phase_not_locally_constant c w x d hci (hpos x hx) hw
  exact hd.mono (by intro t ht; simpa using ht)

theorem shifted_phase_target_slice_bound {J : ℕ} (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (c w : Fin J → ℝ) (hc : ∀ l, 0 < c l)
    (hnz : ∀ x ∈ Icc a b, deriv (shiftedPhase c w) x ≠ 0) :
    ∃ B ≥ 0, ∃ E > 0, ∀ e : ℝ, 0 < e → e ≤ E → ∀ x N,
      e*‖∑ j ∈ meshSlice N (fun j => x+j*e^2) a b,
        phasor (2*Real.pi*(shiftedPhase c w (x+j*e^2)/e))‖ ≤ B := by
  let G := shiftedPhase c w
  have H (x : ℝ) (hx : x ∈ Icc a b) : AnalyticAt ℝ G x :=
    shifted_phase_analytic c w x (fun l => by linarith [ha,hx.1,hc l])
  have HC : ContinuousOn (fun x => |deriv G x|) (Icc a b) := fun x hx =>
    (H x hx).deriv.continuousAt.continuousWithinAt.abs
  have HCC : ContinuousOn (deriv (deriv G)) (Icc a b) := fun x hx =>
    (H x hx).deriv.deriv.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) HC
  let lam := |deriv G z|
  have hlam : 0 < lam := abs_pos.mpr (hnz z hz)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn HCC
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn HC
  let C' := max 1 C
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_left ..)
  let E := 1/(4*C')
  have hE : 0 < E := by dsimp [E]; positivity
  let D := 2*(4*lam)⁻¹ + 4*Real.pi*(max 0 M)*(b-a)/(4*lam)^2
  have hD : 0 ≤ D := by
    have hspan : 0 < b-a := sub_pos.mpr hab
    dsimp [D]
    positivity
  refine ⟨D+E,by positivity,E,hE,?_⟩
  intro e he heE x N
  have hsm : e*C' ≤ 1/4 := (le_div_iff₀ hC').1 (by
    convert heE using 1
    dsimp [E]
    ring)
  have hD' : 0 ≤ D/e := div_nonneg hD he.le
  have HA := mesh_slice_extend_bound N x (e^2) a b (D/e) (sq_pos_of_pos he) hD'
    (fun j => 2*Real.pi*(G (x+j*e^2)/e)) (fun l r hlr hl hr => by
      have HE : r-l-1+1 = r-l := by omega
      have HT : x+(l:ℝ)*e^2+((r-l-1+1:ℕ):ℝ)*e^2 ≤ b := by
        rw [HE,Nat.cast_sub hlr.le]
        linarith
      have HB := one_interval_target_fourier_bound G a b (max 0 M) lam C' e
        (le_max_left ..) hlam he hsm
        (fun t ht => (H t ht).differentiableAt)
        (fun t ht => (H t ht).deriv.differentiableAt)
        (fun t ht => (by simpa only [Real.norm_eq_abs] using hM t ht : |deriv (deriv G) t| ≤ M).trans
          (le_max_right ..))
        (fun t ht => ⟨hmin ht,(by simpa only [Real.norm_eq_abs,abs_abs] using hC t ht :
          |deriv G t| ≤ C).trans (le_max_right ..)⟩) (x+l*e^2) (r-l-1) hl HT
      apply (le_div_iff₀ he).2
      rw [mul_comm _ e]
      rw [sum_Ico_eq_sum_range,← HE]
      have HS : (∑ j ∈ range (r-l-1+1), phasor
          (2*Real.pi*(G (x+((l+j:ℕ):ℝ)*e^2)/e))) =
          ∑ j ∈ range (r-l-1+1), phasor
          (2*Real.pi*(G (x+(l:ℝ)*e^2+(j:ℝ)*e^2)/e)) := by
        apply sum_congr rfl
        intro j hj
        have E : x+((l+j:ℕ):ℝ)*e^2 = x+(l:ℝ)*e^2+(j:ℝ)*e^2 := by push_cast; ring
        rw [E]
      change e * ‖∑ j ∈ range (r-l-1+1), phasor
          (2*Real.pi*(G (x+((l+j:ℕ):ℝ)*e^2)/e))‖ ≤ D
      rw [HS]
      exact HB)
  exact (mul_le_mul_of_nonneg_left HA he.le).trans (by
    rw [mul_add,mul_one,mul_div_cancel₀ _ he.ne']
    linarith)


theorem shifted_phase_target_fourier_cancellation {ι : Type*} {L : Filter ι} {J : ℕ}
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (c w : Fin J → ℝ) (hc : ∀ l, 0 < c l) (hci : Function.Injective c) (hw : w ≠ 0)
    (e : ι → ℝ) (he : ∀ i, 0 < e i) (h0 : Tendsto e L (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ i in L, ∀ x N, (e i)^2*‖∑ j ∈ meshSlice N (fun j => x+j*(e i)^2) a b,
      phasor (2*Real.pi*(shiftedPhase c w (x+j*(e i)^2)/e i))‖ ≤ ε := by
  let S := (shifted_phase_finite_stationary a b ha c w hc hci hw).toFinset
  have h2 : Tendsto (fun i => (e i)^2) L (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using h0.pow 2
  refine finite_exception_mesh_cancellation a b hab S (fun i => (e i)^2)
    (fun i => sq_pos_of_pos (he i))
    (fun i x j => 2*Real.pi*(shiftedPhase c w (x+(j:ℝ)*(e i)^2)/e i)) ?_ h2
  intro A B hA hAB hB hnot ε hε
  have hnz : ∀ x ∈ Icc A B, deriv (shiftedPhase c w) x ≠ 0 := by
    intro x hx hz
    refine hnot x ((Set.Finite.mem_toFinset _).mpr ⟨⟨hA.trans hx.1,hx.2.trans hB⟩,hz⟩) hx
  obtain ⟨K,hK,E,hE,HK⟩ := shifted_phase_target_slice_bound A B (ha.trans_le hA) hAB c w hc hnz
  have H := (tendsto_order.mp h0).2 E hE
  have hK0 : Tendsto (fun i => e i*K) L (𝓝 0) := by simpa only [zero_mul] using h0.mul_const K
  filter_upwards [H,(tendsto_order.mp hK0).2 ε hε] with i hi hiK x N
  have Z := HK (e i) (he i) hi.le x N
  have H := (mul_le_mul_of_nonneg_left Z (he i).le).trans hiK.le
  rwa [← mul_assoc, ← pow_two] at H

end ErdosT3
