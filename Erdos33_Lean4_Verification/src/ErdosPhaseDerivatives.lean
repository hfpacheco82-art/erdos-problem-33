import ErdosPhaseSeparation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace ErdosT3

open Filter Finset Set
open scoped BigOperators Topology

noncomputable def phaseCoeff : ℕ → ℝ
  | 0 => 1
  | k+1 => phaseCoeff k*((1/2:ℝ)-(k:ℝ))

theorem phaseCoeff_ne_zero (k : ℕ) : phaseCoeff k ≠ 0 := by
  induction k with
  | zero => norm_num [phaseCoeff]
  | succ k ih =>
    rw [phaseCoeff]
    apply mul_ne_zero ih
    rcases Nat.eq_zero_or_pos k with h|h
    · simp [h]
    · have h' : (1:ℝ)≤k := by exact_mod_cast h
      intro H; linarith

noncomputable def shiftedPhase {n : ℕ} (c w : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w i*Real.sqrt (x+c i)

noncomputable def phaseJet {n : ℕ} (c w : Fin n → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i, (w i*phaseCoeff k)*(x+c i)^((1/2:ℝ)-(k:ℝ))

theorem phaseJet_step {n : ℕ} (c w : Fin n → ℝ) (k : ℕ) (x : ℝ) (hx : ∀ i, 0<x+c i) :
    HasDerivAt (phaseJet c w k) (phaseJet c w (k+1) x) x := by
  unfold phaseJet
  apply HasDerivAt.sum
  intro i _
  have E := ((hasDerivAt_id x).add_const (c i)).rpow_const (p := (1/2:ℝ)-(k:ℝ))
    (Or.inl (ne_of_gt (hx i)))
  have F := E.const_mul (w i*phaseCoeff k)
  simp only [id_eq,one_mul,mul_one] at F
  convert F using 1
  · rw [phaseCoeff,Nat.cast_succ, show (1/2:ℝ)-((k:ℝ)+1)=(1/2:ℝ)-(k:ℝ)-1 by ring]
    ring

theorem phaseJet_iterated {n : ℕ} (c w : Fin n → ℝ) (k : ℕ) (x : ℝ) (hx : ∀ i, 0<x+c i) :
    iteratedDeriv k (shiftedPhase c w) x = phaseJet c w k x := by
  induction k generalizing x with
  | zero => simp [phaseJet,shiftedPhase,phaseCoeff,Real.sqrt_eq_rpow]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hne : ∀ᶠ y in 𝓝 x, ∀ i, 0<y+c i := by
      rw [Filter.eventually_all]
      intro i
      exact ((continuous_id.add continuous_const).continuousAt.tendsto)
        (Ioi_mem_nhds (hx i))
    have E : iteratedDeriv k (shiftedPhase c w) =ᶠ[𝓝 x] phaseJet c w k :=
      hne.mono fun y hy => ih y hy
    rw [E.deriv_eq]
    exact (phaseJet_step c w k x hx).deriv

theorem shifted_derivative_detects {n : ℕ} (c w : Fin n → ℝ) (x : ℝ)
    (hc : Function.Injective c) (hx : ∀ i, 0<x+c i) (hw : w≠0) :
    ∃ k : Fin n, iteratedDeriv (k.val+1) (shiftedPhase c w) x ≠ 0 := by
  by_contra! h
  apply hw
  apply shifted_jet_moments c w x hc hx
  intro k
  have E := h k
  rw [phaseJet_iterated c w _ x hx] at E
  have F : phaseJet c w (k.val+1) x =
      phaseCoeff (k.val+1) * ∑ i, (w i/Real.sqrt (x+c i))*((x+c i)⁻¹)^k.val := by
    unfold phaseJet
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have hp := hx i
    have hh : (x+c i)^((1/2:ℝ)-(((k.val+1):ℕ):ℝ)) =
        (Real.sqrt (x+c i))⁻¹*((x+c i)⁻¹)^k.val := by
      rw [Nat.cast_succ, show (1/2:ℝ)-((k.val:ℝ)+1) =
        ((1/2:ℝ)-1)-(k.val:ℝ) by ring, Real.rpow_sub hp,
        Real.rpow_sub hp,Real.rpow_one,← Real.sqrt_eq_rpow,Real.rpow_natCast,inv_pow]
      have hsq := Real.sq_sqrt hp.le
      have hh' : Real.sqrt (x+c i) / (x+c i) = (Real.sqrt (x+c i))⁻¹ := by
        apply (div_eq_iff (ne_of_gt hp)).mpr
        rw [← hsq, pow_two]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]
      rw [hh',div_eq_mul_inv]
    rw [hh,div_eq_mul_inv]
    ring
  rw [F] at E
  exact (mul_eq_zero.mp E).resolve_left (phaseCoeff_ne_zero _)


theorem derivative_positive_order_const (k : ℕ) (b : ℝ) :
    iteratedDeriv (k+1) (fun _ : ℝ => b) = 0 := by
  induction k with
  | zero => ext x; simp [iteratedDeriv_succ]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    ext x; simp

theorem shifted_phase_not_locally_constant {n : ℕ} (c w : Fin n → ℝ) (x b : ℝ)
    (hc : Function.Injective c) (hx : ∀ i, 0<x+c i) (hw : w≠0) :
    ¬ shiftedPhase c w =ᶠ[𝓝 x] (fun _ => b) := by
  intro he
  obtain ⟨k,hk⟩ := shifted_derivative_detects c w x hc hx hw
  apply hk
  rw [he.iteratedDeriv_eq _, derivative_positive_order_const]
  rfl

/-- The reduction from t² to affine transport uses one extra, zero shift;
    it excludes all affine local combinations, not just constant phases. -/
theorem quadratic_phase_not_locally_affine {n : ℕ} (c w : Fin n → ℝ) (x a b : ℝ)
    (hc : Function.Injective c) (hp : ∀ i, 0<c i) (hx : 0<x) (hw : w≠0) :
    ¬ (fun t => shiftedPhase c w (t^2)) =ᶠ[𝓝 x] (fun t => a*t+b) := by
  intro he
  let c' : Fin (n+1) → ℝ := Fin.cons 0 c
  let w' : Fin (n+1) → ℝ := Fin.cons (-a) w
  have hc' : Function.Injective c' := by
    intro i j h
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · rename_i j
      change 0 = c j at h
      linarith [hp j]
    · rename_i i
      change c i = 0 at h
      linarith [hp i]
    · exact congrArg Fin.succ (hc h)
  have he' : w' ≠ 0 := by
    intro h
    apply hw
    ext i
    exact congrFun h i.succ
  have hp' (i : Fin (n+1)) : 0<x^2+c' i := by
    induction i using Fin.cases
    · change 0<x^2+0; positivity
    · rename_i i
      change 0<x^2+c i
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hp i)
  apply shifted_phase_not_locally_constant c' w' (x^2) b hc' hp' he'
  have ht : Tendsto Real.sqrt (𝓝 (x^2)) (𝓝 x) := by
    have Ht : Tendsto Real.sqrt (𝓝 (x^2)) (𝓝 (Real.sqrt (x^2))) :=
      Real.continuous_sqrt.continuousAt.tendsto
    rwa [Real.sqrt_sq hx.le] at Ht
  have hh : ∀ᶠ y in 𝓝 (x^2), 0<y := Ioi_mem_nhds (sq_pos_of_pos hx)
  filter_upwards [he.comp_tendsto ht,hh] with y H hy
  change shiftedPhase c w ((Real.sqrt y)^2) = a*Real.sqrt y+b at H
  rw [Real.sq_sqrt hy.le] at H
  unfold shiftedPhase c' w'
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, add_zero]
  unfold shiftedPhase at H
  linarith [H]

#print axioms quadratic_phase_not_locally_affine
#print axioms phaseJet_step
#print axioms phaseJet_iterated
#print axioms shifted_derivative_detects
end ErdosT3
