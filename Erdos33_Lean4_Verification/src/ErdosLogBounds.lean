import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

noncomputable def logLoss (z : ℝ) : ℝ := -Real.log (1-z)

theorem hasDerivAt_logLoss (z : ℝ) (hz : z < 1) :
    HasDerivAt logLoss (1/(1-z)) z := by
  have H := ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).log
    (show 1-z ≠ 0 by linarith)
  simpa [logLoss,neg_div] using H.neg

theorem logLoss_zero : logLoss 0=0 := by simp [logLoss]

theorem logLoss_strict_convex : StrictConvexOn ℝ (Iio (1:ℝ)) logLoss := by
  refine ⟨convex_Iio 1,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hX : 0 < 1-x := sub_pos.mpr hx
  have hY : 0 < 1-y := sub_pos.mpr hy
  have H := strictConcaveOn_log_Ioi.2 (show 1-x ∈ Ioi (0:ℝ) from hX)
    (show 1-y ∈ Ioi (0:ℝ) from hY) (show 1-x≠1-y by intro h; exact hxy (by linarith))
    ha hb hab
  simp only [smul_eq_mul] at H ⊢
  have E : 1-(a*x+b*y)=a*(1-x)+b*(1-y) := by linarith only [hab]
  unfold logLoss
  rw [E]
  linarith

theorem logLoss_jensen_bound (z : ℝ) (hz₀ : 0≤z) (hz : z<1) :
    2*z/(2-z) ≤ logLoss z := by
  let f := fun t : ℝ => logLoss t-2*t/(2-t)
  have D (t : ℝ) (ht : t ∈ Icc 0 z) :
      HasDerivAt f (1/(1-t)-4/(2-t)^2) t := by
    have H₀ := hasDerivAt_logLoss t (ht.2.trans_lt hz)
    have H₁ := ((hasDerivAt_id t).const_mul (2:ℝ)).div
      ((hasDerivAt_const t (2:ℝ)).sub (hasDerivAt_id t)) (show (2:ℝ)-t≠0 by linarith [ht.2])
    convert H₀.sub H₁ using 1
    dsimp
    congr 1
    ring
  have HF : MonotoneOn f (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      (fun t ht => (D t ht).continuousAt.continuousWithinAt)
      (fun t ht => (D t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have h := interior_subset ht
    rw [(D t h).deriv]
    have h₁ : 0 < (1:ℝ)-t := by linarith [h.2]
    have h₂ : 0 < (2:ℝ)-t := by linarith [h.2]
    rw [sub_nonneg]
    apply (div_le_div_iff₀ (pow_pos h₂ 2) h₁).2
    nlinarith only [sq_nonneg t]
  have H := HF (show (0:ℝ) ∈ Icc 0 z from ⟨le_rfl,hz₀⟩)
    (show z ∈ Icc 0 z from ⟨hz₀,le_rfl⟩) hz₀
  simpa [f,logLoss_zero,sub_nonneg] using H

theorem logLoss_ge_self (z : ℝ) (hz₀ : 0≤z) (hz : z<1) : z ≤ logLoss z := by
  apply le_trans _ (logLoss_jensen_bound z hz₀ hz)
  apply (le_div_iff₀ (by linarith : 0 < 2-z)).2
  nlinarith only [sq_nonneg z]

theorem cubic_exp_lower (x : ℝ) (hx : 0 ≤ x) :
    1+x+x^2/2+x^3/6 ≤ Real.exp x := by
  have H := Real.sum_le_exp_of_nonneg hx 4
  convert H using 1
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_root_gain (q : ℝ) (hq : 1<q) :
    (9/4:ℝ)*Real.log q ≤ Real.sqrt (q^2-1) := by
  let v := Real.log q
  have hv : 0 < v := Real.log_pos hq
  have hq₀ : 0 < q := by linarith
  have H := cubic_exp_lower (2*v) (by positivity)
  have E : Real.exp (2*v)=q^2 := by dsimp [v]; rw [two_mul,Real.exp_add,Real.exp_log hq₀,pow_two]
  rw [E] at H
  have HP : 0 ≤ (4/3:ℝ)*v^2-(49/16:ℝ)*v+2 := by
    nlinarith only [sq_nonneg (v-147/128)]
  have HP' := mul_nonneg HP hv.le
  apply (Real.le_sqrt (by positivity) (by nlinarith only [hq,sq_nonneg (q-1)])).2
  nlinarith only [H,HP']

end ErdosT3
