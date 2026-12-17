import ErdosMomentFinal

namespace ErdosT3

open Filter Set
open scoped Topology

/-- Uniform physical first-moment convergence on one complete phase. -/
theorem residual_first_moment_uniform (s : ℝ) (hs : 4/3 ≤ s) :
    TendstoUniformlyOn
      (fun k u => residualMoment s (momentCut s (fun _ => u) k) /
        (momentCut s (fun _ => u) k:ℝ))
      (momentProfile s) atTop (Icc 1 s) := by
  classical
  let f := fun k u => residualMoment s (momentCut s (fun _ => u) k) /
        (momentCut s (fun _ => u) k:ℝ)
  let p := momentProfile s
  change TendstoUniformlyOn f p atTop (Icc 1 s)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra H
  have B : ∃ᶠ k in atTop, ∃ u ∈ Icc 1 s, ε ≤ dist (p u) (f k u) := by
    simpa only [not_forall, not_lt, exists_prop] using (not_eventually.mp H)
  obtain ⟨q,hq,hbad⟩ := extraction_of_frequently_atTop B
  choose v hv hbad' using hbad
  obtain ⟨z,hz,r,hr,hvr⟩ := isCompact_Icc.tendsto_subseq hv
  let j := q ∘ r
  have hj : StrictMono j := hq.comp hr
  let w : ℕ → ℝ := fun k =>
    if h : ∃ n, j n = k then v (r (Classical.choose h)) else z
  have hw (n : ℕ) : w (j n) = v (r n) := by
    have Hn : ∃ m, j m = j n := ⟨n,rfl⟩
    dsimp only [w]
    rw [dif_pos Hn]
    rw [hj.injective (Classical.choose_spec Hn)]
  have hwI (k : ℕ) : w k ∈ Icc 1 s := by
    dsimp [w]; split_ifs
    · exact hv _
    · exact hz
  have hwz : Tendsto w atTop (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr (fun δ hδ => ?_)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hvr δ hδ)
    filter_upwards [eventually_ge_atTop (j N)] with k hk
    dsimp only [w]
    split_ifs with h
    · have hJ : N ≤ Classical.choose h := hj.le_iff_le.mp (hk.trans_eq (Classical.choose_spec h).symm)
      exact hN _ hJ
    · simpa using hδ
  have HF : Tendsto (fun k => f k (w k)) atTop (𝓝 (p z)) := by
    simpa only [f, p, momentCut] using
      residual_first_moment_profile s hs w z hz hwz (Eventually.of_forall hwI)
  have HP : Tendsto (fun n => p (v (r n))) atTop (𝓝 (p z)) :=
    ((moment_profile_analytic (by linarith : 1 < s)).2.1 z hz).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hvr,Eventually.of_forall (fun n => hv (r n))⟩)
  have HF' : Tendsto (fun n => f (q (r n)) (v (r n))) atTop (𝓝 (p z)) := by
    exact (HF.comp hj.tendsto_atTop).congr (fun n => by simp only [Function.comp_apply, ← hw n, j])
  have HC := HP.dist HF'
  rw [dist_self] at HC
  have he := (tendsto_order.mp HC).2 ε hε
  exact (he.and (Eventually.of_forall (fun n => hbad' (r n)))).exists.elim
    (fun n h => (not_lt_of_ge h.2) h.1)

end ErdosT3
