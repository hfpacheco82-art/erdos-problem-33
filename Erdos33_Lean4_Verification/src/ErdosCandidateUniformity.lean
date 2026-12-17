import ErdosFiniteCandidateDensity

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

/-- Uniform in every eligible candidate origin and both parities at each
    horizon. The envelope may grow arbitrarily, subject only to o(R²). -/
theorem prefix_candidate_gap_density_uniform {J : ℕ} (s : ℝ) (hs : 4/3 ≤ s)
    (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k)
    (hUt : Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ (p d : ℕ), p ≤ 1 →
      |(d:ℝ)-SquareResidual.b s k| ≤ U k →
      |(prefixCandidateGapCount (J:=J) s k p d a b:ℝ)/s^k -
        (∫ x in a..b, ∏ l : Fin J, max 0 (1-limitTargetRamp s l.val (x^2)))| < ε := by
  classical
  intro ε hε
  let I := ∫ x in a..b, ∏ l : Fin J, max 0 (1-limitTargetRamp s l.val (x^2))
  let Good := fun (k p d : ℕ) => |(prefixCandidateGapCount (J:=J) s k p d a b:ℝ)/s^k-I| < ε
  let Bad := fun k : ℕ => ∃ p d : ℕ, p ≤ 1 ∧ |(d:ℝ)-SquareResidual.b s k| ≤ U k ∧ ¬ Good k p d
  have Hchoice (k : ℕ) : ∃ p d : ℕ, p ≤ 1 ∧ |(d:ℝ)-SquareResidual.b s k| ≤ U k ∧ (Bad k → ¬Good k p d) := by
    by_cases H : Bad k
    · obtain ⟨p,d,hp,hd,hh⟩ := H
      exact ⟨p,d,hp,hd,fun _ => hh⟩
    · exact ⟨0,SquareResidual.b s k,by decide,by simpa using hU k,fun h => (H h).elim⟩
  choose p d hp hd hh using Hchoice
  have HU : Tendsto (fun k => ((d k:ℝ)-SquareResidual.b s k)/(s^k)^2) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [Metric.tendsto_nhds.mp hUt δ hδ] with k hk
    have HR : 0 < (s^k)^2 := sq_pos_of_pos (pow_pos (by linarith) k)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (hU k) HR.le)] at hk
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg HR.le]
    exact (div_le_div_of_nonneg_right (hd k) HR.le).trans_lt hk
  have HG : ∀ᶠ k in atTop, Good k (p k) (d k) := by
    simpa only [Real.dist_eq,Good,I] using
      Metric.tendsto_nhds.mp (prefix_candidate_gap_density s hs p d hp HU ha hab) ε hε
  filter_upwards [HG] with k hk p' d' hp' hd'
  change Good k p' d'
  by_contra hn
  exact hh k ⟨p',d',hp',hd',hn⟩ hk

end ErdosT3
