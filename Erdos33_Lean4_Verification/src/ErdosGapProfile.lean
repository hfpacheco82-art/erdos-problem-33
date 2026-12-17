import ErdosTail
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.NormedSpace.FunctionSeries

namespace ErdosT3

open Filter Set Finset
open scoped Topology BigOperators

/-- Here q = s⁻² and the Lean index n is the original ℓ-1. -/
noncomputable def gapTerm (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (1-q^2) * q^n / Real.sqrt (x^2 + 1 - q^(2*(n+1)))

noncomputable def gapProfile (q x : ℝ) : ℝ := ∏' n : ℕ, (1-gapTerm q n x)

theorem gapTerm_bounds {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (n : ℕ) (x : ℝ) (hx : a ≤ x) :
    0 ≤ gapTerm q n x ∧
      gapTerm q n x ≤ (Real.sqrt (1-q^2) / Real.sqrt (a^2+1-q^2))*q^n := by
  have Hq : q^(2*(n+1)) ≤ q^2 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have Ha : a^2 ≤ x^2 := by gcongr
  have H0 : 0 < 1-q^2 := by nlinarith [mul_pos (sub_pos.mpr hq1) (show 0<1+q by linarith)]
  have Hb : 0 < Real.sqrt (a^2+1-q^2) := Real.sqrt_pos.2 (by linarith [sq_nonneg a])
  have Hx : Real.sqrt (a^2+1-q^2) ≤ Real.sqrt (x^2+1-q^(2*(n+1))) :=
    Real.sqrt_le_sqrt (by linarith)
  unfold gapTerm
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) Hb Hx

theorem gapRatio_lt_one {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    Real.sqrt (1-q^2) / Real.sqrt (a^2+1-q^2) < 1 := by
  have H0 : 0 < 1-q^2 := by nlinarith [mul_pos (sub_pos.mpr hq1) (show 0<1+q by linarith)]
  have Hb : 0 < Real.sqrt (a^2+1-q^2) := Real.sqrt_pos.2 (by linarith [sq_nonneg a])
  apply (div_lt_iff₀ Hb).2
  rw [one_mul]
  exact Real.sqrt_lt_sqrt H0.le (by nlinarith only [sq_pos_of_pos ha])

theorem gap_log_bound {p r b : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) (hr : r < 1)
    (hpb : p ≤ b) : ‖Real.log (1-p)‖ ≤ b/(1-r) := by
  have hp0 : 0 < 1-p := by linarith
  have hr0 : 0 < 1-r := by linarith
  have hL : Real.log (1-p) ≤ 0 := Real.log_nonpos hp0.le (by linarith)
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
  rw [Real.log_inv] at H
  rw [Real.norm_eq_abs, abs_of_nonpos hL]
  calc
    -Real.log (1-p) ≤ (1-p)⁻¹ - 1 := H
    _ = p/(1-p) := by field_simp [ne_of_gt hp0]
    _ ≤ b/(1-r) := (div_le_div_of_nonneg_left hp hr0 (by linarith)).trans
      (div_le_div_of_nonneg_right hpb hr0.le)

theorem gap_profile_analytic {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    (∀ x ≥ a, 0 < gapProfile q x) ∧ ContinuousOn (gapProfile q) (Ici a) ∧
    TendstoUniformlyOn
      (fun N x => ∏ n ∈ range N, (1-gapTerm q n x)) (gapProfile q) atTop (Ici a) := by
  let r := Real.sqrt (1-q^2) / Real.sqrt (a^2+1-q^2)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := gapRatio_lt_one hq0 hq1 ha
  have bound (n : ℕ) (x : ℝ) (hx : x ∈ Ici a) :
      0 ≤ gapTerm q n x ∧ gapTerm q n x ≤ r*q^n := gapTerm_bounds hq0 hq1 ha n x hx
  have hlt (n : ℕ) (x : ℝ) (hx : x ∈ Ici a) : gapTerm q n x ≤ r :=
    (bound n x hx).2.trans (by
      have hh := pow_le_one₀ hq0.le hq1.le (n := n)
      simpa using mul_le_mul_of_nonneg_left hh hr0)
  have hf (n : ℕ) (x : ℝ) (hx : x ∈ Ici a) : 0 < 1-gapTerm q n x := by
    have := hlt n x hx
    linarith
  let g := fun n x => Real.log (1-gapTerm q n x)
  let u := fun n : ℕ => (r/(1-r))*q^n
  have hu : Summable u := (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  have hbound (n : ℕ) (x : ℝ) (hx : x ∈ Ici a) : ‖g n x‖ ≤ u n := by
    have H := gap_log_bound (bound n x hx).1 (hlt n x hx) hr1 (bound n x hx).2
    simpa [g,u,div_mul_eq_mul_div] using H
  have hs (x : ℝ) (hx : x ∈ Ici a) : Summable (fun n => g n x) :=
    hu.of_norm_bounded _ (fun n => hbound n x hx)
  have HE (x : ℝ) (hx : x ∈ Ici a) :
      Real.exp (∑' n, g n x) = gapProfile q x :=
    Real.rexp_tsum_eq_tprod (fun n => hf n x hx) (hs x hx)
  refine ⟨fun x hx => HE x hx ▸ Real.exp_pos _, ?_, ?_⟩
  · have Hct (n : ℕ) : ContinuousOn (g n) (Ici a) := by
      apply ContinuousOn.log _ (fun x hx => ne_of_gt (hf n x hx))
      apply continuousOn_const.sub
      unfold gapTerm
      apply continuousOn_const.div (by fun_prop)
      intro x hx
      have hpow : q^(2*(n+1)) ≤ q^2 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      have hq : 0 < 1-q^2 := by
        nlinarith [mul_pos (sub_pos.mpr hq1) (show 0<1+q by linarith)]
      exact ne_of_gt (Real.sqrt_pos.2 (by linarith [sq_nonneg x]))
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_tsum Hct hu hbound)).congr (fun x hx => (HE x hx).symm)
  · have hU := tendstoUniformlyOn_tsum_nat hu hbound
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU ε hε] with N hN x hx
    have hlogneg (n : ℕ) : g n x ≤ 0 := Real.log_nonpos (hf n x hx).le (by
      linarith [(bound n x hx).1])
    have hsum : (∑ n ∈ range N, g n x) ≤ 0 := sum_nonpos (fun n _ => hlogneg n)
    have htsum : (∑' n, g n x) ≤ 0 := tsum_nonpos hlogneg
    have hexp (A B : ℝ) (hA : A ≤ 0) (hB : B ≤ 0) :
        dist (Real.exp A) (Real.exp B) ≤ dist A B := by
      have aux (a b : ℝ) (hab : a ≤ b) (hb : b ≤ 0) : Real.exp b - Real.exp a ≤ b-a := by
        have h1 : 0 ≤ 1 - Real.exp (a-b) := by
          have H := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hab); linarith
        calc
          _ = Real.exp b * (1-Real.exp (a-b)) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
          _ ≤ 1 - Real.exp (a-b) := by
            simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hb) h1
          _ ≤ _ := by linarith [Real.add_one_le_exp (a-b)]
      rcases le_total A B with h|h
      · rw [dist_comm, dist_comm A B, Real.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
            abs_of_nonneg (sub_nonneg.mpr h)]
        exact aux A B h hB
      · rw [Real.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
            abs_of_nonneg (sub_nonneg.mpr h)]
        exact aux B A h hA
    have HS : Real.exp (∑ n ∈ range N, g n x) =
        ∏ n ∈ range N, (1-gapTerm q n x) := by
      rw [Real.exp_sum]
      exact prod_congr rfl fun n _ => Real.exp_log (hf n x hx)
    rw [← HS, ← HE x hx]
    exact (hexp _ _ htsum hsum).trans_lt (hN x hx)


theorem gapTerm_original (s q : ℝ) (hs : 1 < s) (hq : q*s^2 = 1) (n : ℕ) (x : ℝ) :
    gapTerm q n x = Real.sqrt (s^4-1) * (s^2)⁻¹^(n+1) /
      Real.sqrt (x^2 + 1 - (s^2)⁻¹^(2*(n+1))) := by
  have hs2 : 0 < s^2 := sq_pos_of_pos (by linarith)
  have he : q = (s^2)⁻¹ := by rw [← one_div]; exact (eq_div_iff (ne_of_gt hs2)).2 hq
  have Hs : 0 ≤ s^4-1 := by
    have H2 : 1 ≤ s^2 := by nlinarith [sq_nonneg (s-1)]
    nlinarith [sq_nonneg (s^2-1)]
  have hq0 : 0 ≤ q := by rw [he]; positivity
  have hq2 : q^2 * s^4 = 1 := by
    calc
      _ = (q*s^2)^2 := by ring
      _ = 1 := by rw [hq]; norm_num
  have h1 : (Real.sqrt (s^4-1) * q)^2 = 1-q^2 := by
    rw [mul_pow,Real.sq_sqrt Hs]
    nlinarith only [hq2]
  have h2 : Real.sqrt (1-q^2) = Real.sqrt (s^4-1)*q := by
    rw [← h1, Real.sqrt_sq (by positivity)]
  rw [← he]
  unfold gapTerm
  rw [h2, pow_succ]
  ring

#print axioms gapTerm_original
#print axioms gapTerm_bounds
#print axioms gap_log_bound
#print axioms gap_profile_analytic

end ErdosT3
