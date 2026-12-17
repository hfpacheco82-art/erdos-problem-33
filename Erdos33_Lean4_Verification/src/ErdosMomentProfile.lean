import ErdosMoments
import Mathlib.Analysis.NormedSpace.FunctionSeries

namespace ErdosT3

open Filter Set Finset
open scoped Topology BigOperators

noncomputable def momentTerm (s : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (s⁻¹)^n * Real.sqrt (u^2-(s⁻¹)^(2*n))

noncomputable def momentProfile (s u : ℝ) : ℝ :=
  Real.sqrt (s^4-1) / u^2 * ∑' n : ℕ, momentTerm s n u

theorem moment_term_bound {s u : ℝ} (hs : 1 < s) (hu : u ∈ Icc 1 s) (n : ℕ) :
    ‖momentTerm s n u‖ ≤ s*(s⁻¹)^n := by
  obtain ⟨hl,hh⟩ := hu
  have hs0 : 0 < s := by linarith
  have h0 : 0 ≤ u := by linarith
  have H : u^2- (s⁻¹)^(2*n) ≤ u^2 := by
    have H' : 0 ≤ (s⁻¹)^(2*n) := by positivity
    linarith
  have E := Real.sqrt_le_sqrt H
  rw [Real.sqrt_sq h0] at E
  have hT : 0 ≤ momentTerm s n u := by unfold momentTerm; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hT, mul_comm s]
  exact mul_le_mul_of_nonneg_left (E.trans hh) (by positivity)

theorem moment_profile_analytic {s : ℝ} (hs : 1 < s) :
    (∀ u ∈ Icc 1 s, Summable (fun n => momentTerm s n u)) ∧
    ContinuousOn (momentProfile s) (Icc 1 s) ∧
    TendstoUniformlyOn (fun N u => ∑ n ∈ range N, momentTerm s n u)
      (fun u => ∑' n, momentTerm s n u) atTop (Icc 1 s) := by
  have hs0 : 0 < s := by linarith
  have hq : s⁻¹ < 1 := (inv_lt_one₀ hs0).2 hs
  have hS : Summable (fun n : ℕ => s*(s⁻¹)^n) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hs0.le) hq).mul_left _
  have hT : ContinuousOn (fun u : ℝ => ∑' n, momentTerm s n u) (Icc 1 s) :=
    continuousOn_tsum (fun n => by unfold momentTerm; fun_prop) hS
      (fun n u hu => moment_term_bound hs hu n)
  refine ⟨fun u hu => hS.of_norm_bounded _ (fun n => moment_term_bound hs hu n), ?_,
    tendstoUniformlyOn_tsum_nat hS (fun n u hu => moment_term_bound hs hu n)⟩
  unfold momentProfile
  apply ContinuousOn.mul _ hT
  exact continuousOn_const.div (by fun_prop) fun u hu => pow_ne_zero 2 (ne_of_gt (by linarith [hu.1]))

theorem moment_term_phase_shift {s : ℝ} (hs : 1 < s) (n : ℕ) :
    momentTerm s n s = s^2*momentTerm s (n+1) 1 := by
  have hs0 : 0 < s := by linarith
  have E : s^2-(s⁻¹)^(2*n) = s^2*(1^2-(s⁻¹)^(2*(n+1))) := by
    rw [show 2*(n+1) = 2*n+2 by omega, pow_add]
    field_simp [ne_of_gt hs0]
    <;> ring
  unfold momentTerm
  rw [E,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs0.le,pow_succ]
  field_simp [ne_of_gt hs0]
  <;> ring

theorem moment_phase_seam {s : ℝ} (hs : 1 < s) : momentProfile s s = momentProfile s 1 := by
  have hs0 : 0 < s := by linarith
  have hS := (moment_profile_analytic hs).1 1 ⟨le_rfl,hs.le⟩
  have hShift : (∑' n, momentTerm s n s) = s^2*(∑' n, momentTerm s (n+1) 1) := by
    simp_rw [moment_term_phase_shift hs]
    rw [tsum_mul_left]
  have hZ : momentTerm s 0 1 = 0 := by norm_num [momentTerm]
  have hRec := hS.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,hZ,zero_add] at hRec
  unfold momentProfile
  rw [hShift, hRec]
  field_simp [ne_of_gt hs0] <;> ring

#print axioms moment_term_bound
#print axioms moment_profile_analytic
#print axioms moment_phase_seam

end ErdosT3
