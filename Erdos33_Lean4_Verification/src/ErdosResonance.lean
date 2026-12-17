import ErdosPhaseDerivatives
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace ErdosT3

open Filter Set
open scoped Topology BigOperators

theorem analytic_level_finite_on_compact {f : ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hf : ∀ x ∈ K, AnalyticAt ℝ f x)
    (b : ℝ) (hne : ∀ x ∈ K, ¬ f =ᶠ[𝓝 x] fun _ => b) :
    {x ∈ K | f x = b}.Finite := by
  by_contra H
  obtain ⟨x,hx,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact H hK (fun _ hz => hz.1)
  have he : ∃ᶠ y in 𝓝[≠] x, f y = b := by
    rw [Filter.Frequently, nhdsWithin, Filter.eventually_inf_principal]
    intro hn
    rw [accPt_iff_frequently] at ha
    exact ha (hn.mono fun y hy hz => hy hz.1 hz.2.2)
  exact hne x hx (((hf x hx).frequently_eq_iff_eventually_eq analyticAt_const).mp he)

theorem eventually_deriv_const_iff_affine {f : ℝ → ℝ} {x a : ℝ}
    (hf : AnalyticAt ℝ f x) :
    (deriv f =ᶠ[𝓝 x] fun _ => a) ↔
      ∃ b, f =ᶠ[𝓝 x] fun t => a*t+b := by
  constructor
  · intro h
    have H := h.and hf.eventually_analyticAt
    obtain ⟨r,hr,hB⟩ := Metric.eventually_nhds_iff_ball.mp H
    have hdiff : DifferentiableOn ℝ f (Metric.ball x r) :=
      fun z hz => (hB z hz).2.differentiableAt.differentiableWithinAt
    have hlin : Differentiable ℝ (fun t : ℝ => a*t) :=
      (differentiable_const a).mul differentiable_id
    have hder : (Metric.ball x r).EqOn (deriv f) (deriv fun t => a*t) := by
      intro z hz
      have hh := (hB z hz).1
      change deriv f z = a at hh
      exact hh.trans (by simpa [id] using ((hasDerivAt_id z).const_mul a).deriv.symm)
    obtain ⟨b,hb⟩ := Metric.isOpen_ball.exists_eq_add_of_deriv_eq
      (convex_ball x r).isPreconnected hdiff hlin.differentiableOn hder
    have HH : ∀ᶠ z in 𝓝 x, z ∈ Metric.ball x r := Metric.ball_mem_nhds x hr
    exact ⟨b, HH.mono fun _ hz => hb hz⟩
  · rintro ⟨b,hb⟩
    filter_upwards [hb.deriv] with t ht
    exact ht.trans (by simpa [id] using (((hasDerivAt_id t).const_mul a).add_const b).deriv)

theorem deriv_not_locally_const_of_not_locally_affine {f : ℝ → ℝ} {x a : ℝ}
    (hf : AnalyticAt ℝ f x) (h : ∀ a b, ¬ f =ᶠ[𝓝 x] fun t => a*t+b) :
    ¬ deriv f =ᶠ[𝓝 x] fun _ => a := by
  intro he
  obtain ⟨b,hb⟩ := (eventually_deriv_const_iff_affine hf).mp he
  exact h a b hb

theorem shifted_phase_analytic {n : ℕ} (c w : Fin n → ℝ) (x : ℝ)
    (hp : ∀ i, 0<x+c i) : AnalyticAt ℝ (shiftedPhase c w) x := by
  apply Finset.analyticAt_sum
  intro i _
  apply analyticAt_const.mul
  have H : AnalyticAt ℝ (fun t : ℝ => t+c i) x := analyticAt_id.add analyticAt_const
  have HL : AnalyticAt ℝ (fun t : ℝ => Real.log (t+c i)*(1/2)) x :=
    (H.log (hp i)).mul (analyticAt_const (v := (1/2:ℝ)))
  have HE : AnalyticAt ℝ Real.exp (Real.log (x+c i)*(1/2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_analytic _
  apply (HE.comp (f := fun t : ℝ => Real.log (t+c i)*(1/2)) (x := x) HL).congr
  have hn : ∀ᶠ t : ℝ in 𝓝 x, 0<t+c i :=
    H.continuousAt.eventually (Ioi_mem_nhds (hp i))
  filter_upwards [hn] with t ht
  change Real.exp (Real.log (t+c i)*(1/2)) = Real.sqrt (t+c i)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

theorem quadratic_phase_analytic {n : ℕ} (c w : Fin n → ℝ) (x : ℝ)
    (hp : ∀ i, 0<c i) : AnalyticAt ℝ (fun t => shiftedPhase c w (t^2)) x := by
  have H : AnalyticAt ℝ (fun t : ℝ => t^2) x := analyticAt_id.pow 2
  exact (shifted_phase_analytic c w (x^2) (fun i => add_pos_of_nonneg_of_pos (sq_nonneg _) (hp i))).comp (f := fun t : ℝ => t^2) (x := x) H

theorem quadratic_phase_finite_derivative_level {n : ℕ} (c w : Fin n → ℝ)
    (a b q : ℝ) (ha : 0<a) (hc : Function.Injective c) (hp : ∀ i, 0<c i) (hw : w≠0) :
    {x ∈ Icc a b | deriv (fun t => shiftedPhase c w (t^2)) x = q}.Finite := by
  apply analytic_level_finite_on_compact isCompact_Icc
    (fun x _ => (quadratic_phase_analytic c w x hp).deriv)
  intro x hx
  apply deriv_not_locally_const_of_not_locally_affine (quadratic_phase_analytic c w x hp)
  exact fun v d => quadratic_phase_not_locally_affine c w x v d hc hp (ha.trans_le hx.1) hw

theorem quadratic_phase_finite_curvature_zeros {n : ℕ} (c w : Fin n → ℝ)
    (a b : ℝ) (ha : 0<a) (hc : Function.Injective c) (hp : ∀ i, 0<c i) (hw : w≠0) :
    {x ∈ Icc a b | deriv (deriv (fun t => shiftedPhase c w (t^2))) x = 0}.Finite := by
  let f := fun t => shiftedPhase c w (t^2)
  have H (x : ℝ) : AnalyticAt ℝ f x := quadratic_phase_analytic c w x hp
  apply analytic_level_finite_on_compact isCompact_Icc (fun x _ => (H x).deriv.deriv)
  intro x hx he
  obtain ⟨d,hd⟩ := (eventually_deriv_const_iff_affine (H x).deriv).mp he
  have hd' : deriv f =ᶠ[𝓝 x] fun _ => d := hd.mono (by intro t ht; simpa using ht)
  exact deriv_not_locally_const_of_not_locally_affine (H x)
    (fun v z => quadratic_phase_not_locally_affine c w x v z hc hp (ha.trans_le hx.1) hw) hd'


/-- The affine slopes responsible for discrete resonances are all reached
    at finitely many points of a positive compact interval. -/
theorem quadratic_phase_finite_integer_resonances {n : ℕ} (c w : Fin n → ℝ)
    (a b : ℝ) (ha : 0<a) (hc : Function.Injective c) (hp : ∀ i, 0<c i) (hw : w≠0) :
    {x ∈ Icc a b | ∃ z : ℤ, deriv (fun t => shiftedPhase c w (t^2)) x = z}.Finite := by
  let f := deriv (fun t => shiftedPhase c w (t^2))
  have hC : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (quadratic_phase_analytic c w x hp).deriv.continuousAt
  have hK : IsCompact (f '' Icc a b) := isCompact_Icc.image hC
  obtain ⟨l,hl⟩ := hK.bddBelow
  obtain ⟨u,hu⟩ := hK.bddAbove
  have hI : (Icc ⌊l⌋ ⌈u⌉ : Set ℤ).Finite := Set.finite_Icc _ _
  apply (hI.biUnion (fun z hz => quadratic_phase_finite_derivative_level c w a b z ha hc hp hw)).subset
  rintro x ⟨hx,z,hz⟩
  have hem : f x ∈ f '' Icc a b := mem_image_of_mem f hx
  have hzl : ((⌊l⌋:ℤ):ℝ) ≤ z := (Int.floor_le l).trans (by simpa [f,hz] using hl hem)
  have hzu : (z:ℝ) ≤ ((⌈u⌉:ℤ):ℝ) := (show f x ≤ u from hu hem).trans (Int.le_ceil u) |> fun e => by simpa [f,hz] using e
  exact mem_iUnion₂.mpr ⟨z,⟨by exact_mod_cast hzl,by exact_mod_cast hzu⟩,hx,hz⟩

end ErdosT3
