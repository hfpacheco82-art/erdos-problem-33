import ErdosFourierHaar
import ErdosOscillation

namespace ErdosT3

open MeasureTheory Filter Set Finset
open scoped Topology BigOperators ENNReal

theorem finite_phasor_sum_to_prod {d : Type*} (S : Finset d) (f : d → ℝ) :
    phasor (∑ i ∈ S, f i) = ∏ i ∈ S, phasor (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phasor]
  | insert j S hj ih => rw [sum_insert hj, prod_insert hj, phasor_add, ih]

theorem torus_character_real_samples {d : Type*} [Fintype d] (n : d → ℤ) (x : d → ℝ) :
    UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) =
      phasor (2*Real.pi*(∑ i, (n i : ℝ)*x i)) := by
  rw [mul_sum,finite_phasor_sum_to_prod]
  unfold UnitAddTorus.mFourier
  apply prod_congr rfl
  intro i _
  rw [fourier_coe_apply]
  unfold phasor
  push_cast
  norm_num
  ring_nf

noncomputable def empiricalProbability {E j : Type*} [MeasurableSpace E]
    (S : Finset j) (hS : S.Nonempty) (x : j → E) : ProbabilityMeasure E :=
  ⟨(S.card:ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (x i), by
    refine ⟨?_⟩
    rw [Measure.smul_apply,Measure.finset_sum_apply]
    have hn : (S.card:ℝ≥0∞) ≠ 0 := by
      exact_mod_cast hS.card_pos.ne'
    simp [ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)]⟩

theorem empirical_probability_integral {E j : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (S : Finset j) (hS : S.Nonempty) (x : j → E) (f : E → ℂ) :
    (∫ y, f y ∂(empiricalProbability S hS x : Measure E)) =
      (S.card:ℝ)⁻¹ • ∑ i ∈ S, f (x i) := by
  change (∫ y, f y ∂((S.card:ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (x i))) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finset_sum_measure (fun i _ => integrable_dirac)]
  simp

theorem empirical_probability_event {E j : Type*} [MeasurableSpace E]
    (S : Finset j) (hS : S.Nonempty) (x : j → E) (A : Set E) [DecidablePred (fun i => x i ∈ A)] (hA : MeasurableSet A) :
    (empiricalProbability S hS x : Measure E) A =
      (S.card:ℝ≥0∞)⁻¹ * ((S.filter fun i => x i ∈ A).card:ℝ≥0∞) := by
  classical
  change ((S.card:ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (x i)) A = _
  rw [Measure.smul_apply,Measure.finset_sum_apply,smul_eq_mul]
  congr 1
  simp only [Measure.dirac_apply' _ hA]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i ∈ A <;> simp [h]

end ErdosT3
