import ErdosE01

namespace ErdosT3
open Filter Set
open scoped Topology

noncomputable def optPoly (s : ℝ) : ℝ := 2*s^4-s^3-s^2-s-1

theorem optPoly_exists : ∃ r : ℝ, (4:ℝ)/3 < r ∧ r < 27/20 ∧ optPoly r = 0 := by
  have hc : Continuous optPoly := by unfold optPoly; fun_prop
  have h := intermediate_value_Icc (a := (4:ℝ)/3) (b := 27/20) (by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Icc (optPoly (4/3)) (optPoly (27/20)) by norm_num [optPoly, Set.mem_Icc])
  obtain ⟨r, ⟨hl,hu⟩, hr⟩ := h
  refine ⟨r, lt_of_le_of_ne hl ?_, lt_of_le_of_ne hu ?_, hr⟩
  · intro he; rw [← he] at hr; norm_num [optPoly] at hr
  · intro he; rw [he] at hr; norm_num [optPoly] at hr

theorem optPoly_strictMono : StrictMonoOn optPoly (Ioi (1:ℝ)) := by
  intro a ha b hb hab
  change 1 < a at ha
  change 1 < b at hb
  have E : optPoly b - optPoly a =
      (b-a) * (2*(a-1)^3 + 2*(a-1)^2*(b-1) + 2*(a-1)*(b-1)^2 + 2*(b-1)^3 +
        7*(a-1)^2 + 7*(a-1)*(b-1) + 7*(b-1)^2 + 8*(a-1) + 8*(b-1) + 2) := by
    unfold optPoly; ring
  have ha' : 0 < a-1 := sub_pos.mpr ha
  have hb' : 0 < b-1 := sub_pos.mpr hb
  apply sub_pos.mp
  rw [E]
  exact mul_pos (sub_pos.mpr hab) (by positivity)

theorem optPoly_unique : ∃! r : ℝ, 1 < r ∧ optPoly r = 0 := by
  obtain ⟨r, hl, hu, hr⟩ := optPoly_exists
  have hr' : r ∈ Ioi (1:ℝ) := by change 1<r; linarith
  refine ⟨r, ⟨hr',hr⟩, ?_⟩
  rintro s ⟨hs,hz⟩
  exact optPoly_strictMono.injOn hs hr' (hz.trans hr.symm)

theorem b1_optPoly (r : ℝ) (hl : (4:ℝ)/3 < r) (hu : r < 27/20) :
    SquareResidual.b r 1 = 1 := by
  rw [SquareResidual.b, pow_one]
  have h0 : 0 ≤ r ^ 2 := sq_nonneg r
  apply (Nat.floor_eq_iff h0).2
  push_cast
  constructor
  · nlinarith [mul_pos (show 0 < r-1 by linarith) (show 0 < r+1 by linarith)]
  · have hh := mul_pos (show 0 < 27/20-r by linarith) (show 0 < 27/20+r by linarith)
    nlinarith

theorem algebraic_construction :
    ∃ r : ℝ, (4:ℝ)/3 < r ∧ r < 27/20 ∧ optPoly r = 0 ∧
      (∀ s : ℝ, 1 < s → SquareResidual.constant r ≤ SquareResidual.constant s) ∧
      (∀ n : ℕ, 0<n → ∃ a v : ℕ, 0<a ∧ SquareResidual.A r a ∧ n=a+v^2) ∧
      (∃ B : ℕ, ∀ n≥B, ∃ a v : ℕ, 0<a ∧ 0<v ∧ SquareResidual.A r a ∧ n=a+v^2) ∧
      limsup (SquareResidual.realRatio r) atTop = SquareResidual.constant r := by
  obtain ⟨r, hl, hu, hr⟩ := optPoly_exists
  have hs : (4:ℝ)/3 ≤ r := hl.le
  have hb := b1_optPoly r hl hu
  refine ⟨r, hl, hu, hr, fun s hh => optimal_root r s hs hh hr, ?_,
    SquareResidual.covers_eventually_positive r hs hb, SquareResidual.limsup_real r hs⟩
  intro n hn
  obtain ⟨a,v,ha,hv⟩ := SquareResidual.covers r hs hb n hn
  exact ⟨a,v,SquareResidual.positive_member r hs ha,ha,hv⟩

theorem P_strict_minimum (a x : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hroot : 2*a^4+7*a^3+8*a^2+2*a-2=0) (hne : x ≠ a) : P a < P x := by
  have hs : 20*a^2+30*a^3+18*a^4+4*a^5-4 = 0 := by
    calc
      _ = 2*(a+1)*(2*a^4+7*a^3+8*a^2+2*a-2) := by ring
      _ = 0 := by rw [hroot]; ring
  have E : a^2*x*(P x-P a) =
      (x-a)^2*(3*a^4*x+2*a^3*x^2+12*a^3*x+a^2*x^3+6*a^2*x^2+15*a^2*x+4)
      + x*(x-a)*(20*a^2+30*a^3+18*a^4+4*a^5-4) := by
    unfold P
    field_simp [ne_of_gt ha, ne_of_gt hx] <;> ring
  rw [hs, mul_zero, add_zero] at E
  have H : 0 < a^2*x*(P x-P a) := by
    rw [E]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
  have Hpos : 0 < a^2*x := by positivity
  exact sub_pos.mp (pos_of_mul_pos_right H Hpos.le)

theorem optPoly_cost_strict (r s : ℝ) (hr : 1 < r) (hs : 1 < s)
    (hz : optPoly r = 0) (hne : s ≠ r) :
    SquareResidual.constant r < SquareResidual.constant s := by
  have hp : 2*(r-1)^4+7*(r-1)^3+8*(r-1)^2+2*(r-1)-2 = 0 := by
    calc
      _ = optPoly r := by unfold optPoly; ring
      _ = 0 := hz
  have he : s-1 ≠ r-1 := by intro h; exact hne (by linarith)
  have H := P_strict_minimum (r-1) (s-1) (by linarith) (by linarith) hp he
  rw [← constant_sq_P r hr, ← constant_sq_P s hs] at H
  have hC (t : ℝ) (ht : 1<t) : 0 ≤ SquareResidual.constant t := by
    unfold SquareResidual.constant SquareResidual.coef
    exact div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by linarith)
  by_contra! h
  have Hbad := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hC r hr) (hC s hs))
  nlinarith only [Hbad,H]

#print axioms P_strict_minimum
#print axioms optPoly_cost_strict
#print axioms optPoly_exists
#print axioms optPoly_strictMono
#print axioms optPoly_unique
#print axioms b1_optPoly
#print axioms algebraic_construction
end ErdosT3
