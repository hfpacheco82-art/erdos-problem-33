import ErdosFourierDense
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace ErdosT3

open MeasureTheory Filter Set
open scoped Topology
attribute [local instance] Real.fact_zero_lt_one
noncomputable section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable def torusUniform (d : Type*) [Fintype d] :
    ProbabilityMeasure (UnitAddTorus d) := ⟨volume, inferInstance⟩

theorem torus_uniform_character {d : Type*} [Fintype d] (n : d → ℤ) :
    (∫ x, UnitAddTorus.mFourier n x ∂(torusUniform d : Measure _)) =
      if n = 0 then (1:ℂ) else 0 := by
  classical
  have H := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := d))) 0 n
  change (∫ x, UnitAddTorus.mFourier n x ∂(volume : Measure (UnitAddTorus d))) = _
  simpa only [UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp,
    ← UnitAddTorus.mFourier_neg, neg_zero, ← UnitAddTorus.mFourier_add, add_zero, zero_add, eq_comm] using H

theorem torus_probability_tendsto_uniform {d : Type*} [Fintype d] {ι : Type*}
    (l : Filter ι) (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (h : ∀ n : d → ℤ, n ≠ 0 →
      Tendsto (fun i => ∫ x, UnitAddTorus.mFourier n x ∂(μ i : Measure _)) l (𝓝 0)) :
    Tendsto μ l (𝓝 (torusUniform d)) := by
  classical
  apply torus_probability_tendsto_of_fourier l μ (torusUniform d)
  intro n
  by_cases hn : n=0
  · subst n
    simpa [UnitAddTorus.mFourier_zero, torus_uniform_character] using
      (tendsto_const_nhds (x := (1:ℂ)) (f := l))
  · simpa only [torus_uniform_character,if_neg hn] using h n hn

theorem torus_counts_tendsto_uniform_of_fourier {d : Type*} [Fintype d] {ι : Type*}
    (l : Filter ι) (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (h : ∀ n : d → ℤ, n ≠ 0 →
      Tendsto (fun i => ∫ x, UnitAddTorus.mFourier n x ∂(μ i : Measure _)) l (𝓝 0))
    (E : Set (UnitAddTorus d)) (hE : (torusUniform d : Measure _) (frontier E) = 0) :
    Tendsto (fun i => (μ i : Measure _) E) l (𝓝 ((torusUniform d : Measure _) E)) :=
  ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (torus_probability_tendsto_uniform l μ h) hE

theorem torus_box_null_frontier {d : Type*} [Fintype d] (A : d → Set UnitAddCircle)
    (hA : ∀ i, (volume : Measure UnitAddCircle) (frontier (A i)) = 0) :
    (torusUniform d : Measure _) (frontier (univ.pi A)) = 0 := by
  have H : frontier (univ.pi A) ⊆ ⋃ i, (fun x : UnitAddTorus d => x i) ⁻¹' frontier (A i) := by
    intro x hx
    by_contra hn
    have HI : x ∈ interior (univ.pi A) := by
      rw [interior_pi_set (Set.finite_univ)]
      intro i _
      have hcl : x i ∈ closure (A i) := by
        have h₁ := image_closure_subset_closure_image (continuous_apply i)
          (Set.mem_image_of_mem (fun y : UnitAddTorus d => y i) hx.1)
        apply closure_mono _ h₁
        rintro _ ⟨y,hy,rfl⟩
        exact hy i (mem_univ i)
      by_contra hni
      exact hn (mem_iUnion.mpr ⟨i,⟨hcl,hni⟩⟩)
    exact hx.2 HI
  apply measure_mono_null H
  apply measure_iUnion_null
  intro i
  change Measure.pi (fun _ : d => (volume : Measure UnitAddCircle))
    ((fun x : UnitAddTorus d => x i) ⁻¹' frontier (A i)) = 0
  exact Measure.pi_eval_preimage_null _ (hA i)

theorem torus_box_counts_tendsto_uniform_of_fourier {d : Type*} [Fintype d] {ι : Type*}
    (l : Filter ι) (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (h : ∀ n : d → ℤ, n ≠ 0 →
      Tendsto (fun i => ∫ x, UnitAddTorus.mFourier n x ∂(μ i : Measure _)) l (𝓝 0))
    (A : d → Set UnitAddCircle)
    (hA : ∀ i, (volume : Measure UnitAddCircle) (frontier (A i)) = 0) :
    Tendsto (fun i => (μ i : Measure _) (univ.pi A)) l
      (𝓝 (∏ i, (volume : Measure UnitAddCircle) (A i))) := by
  convert torus_counts_tendsto_uniform_of_fourier l μ h _ (torus_box_null_frontier A hA) using 2
  exact (MeasureTheory.volume_pi_pi A).symm

end
end ErdosT3

#print axioms ErdosT3.torus_box_counts_tendsto_uniform_of_fourier
#print axioms ErdosT3.torus_uniform_character
