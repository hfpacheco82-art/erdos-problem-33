import ErdosFourierArcs
import ErdosFourierEmpirical

namespace ErdosT3

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology BigOperators

attribute [local instance] Real.fact_zero_lt_one
noncomputable section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

noncomputable def fractionalBoxCount {d j : Type*} [Fintype d] (S : Finset j)
    (x : j → d → ℝ) (p : d → ℝ) : ℕ := by
  classical
  exact (S.filter fun a => ∀ i, p i < Int.fract (x a i)).card

theorem empirical_phase_box_tendsto {d j ι : Type*} [Fintype d] (l : Filter ι)
    (S : ι → Finset j) (hS : ∀ i, (S i).Nonempty)
    (x : ι → j → d → ℝ) (p : d → ℝ) (hp : ∀ k, 0≤p k)
    (hh : ∀ m : d → ℤ, m ≠ 0 →
      Tendsto (fun i => ((S i).card:ℝ)⁻¹ •
        ∑ a ∈ S i, phasor (2*Real.pi*(∑ k, (m k:ℝ)*x i a k))) l (𝓝 0)) :
    Tendsto (fun i => ((S i).card:ℝ≥0∞)⁻¹ * (fractionalBoxCount (S i) (x i) p:ℝ≥0∞)) l
      (𝓝 (∏ k, ENNReal.ofReal (1-p k))) := by
  classical
  let v (i : ι) (a : j) : UnitAddTorus d := fun k => x i a k
  let μ (i : ι) := empiricalProbability (S i) (hS i) (v i)
  let A (k : d) : Set UnitAddCircle := (fun z : ℝ => (z:UnitAddCircle)) '' Ioo (p k) 1
  have H (m : d → ℤ) (hm : m≠0) :
      Tendsto (fun i => ∫ q, UnitAddTorus.mFourier m q ∂(μ i : Measure _)) l (𝓝 0) := by
    convert hh m hm using 1
    ext i
    rw [empirical_probability_integral]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    exact torus_character_real_samples m (x i a)
  have HA (k : d) : (volume : Measure UnitAddCircle) (frontier (A k)) = 0 :=
    unit_circle_open_arc_null_frontier (p k)
  have HB (k : d) : (volume : Measure UnitAddCircle) (A k) = ENNReal.ofReal (1-p k) :=
    unit_circle_open_arc_haar (p k) (hp k)
  have HM : MeasurableSet (univ.pi A) :=
    MeasurableSet.univ_pi fun k => (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  have hC (i : ι) : (μ i : Measure _) (univ.pi A) =
      ((S i).card:ℝ≥0∞)⁻¹ * (fractionalBoxCount (S i) (x i) p:ℝ≥0∞) := by
    rw [empirical_probability_event _ _ _ _ HM]
    congr 2
    unfold fractionalBoxCount
    congr 1
    ext a
    simp only [Finset.mem_filter,Set.mem_pi,mem_univ,true_implies]
    exact ⟨fun h => ⟨h.1, fun k => (unit_circle_open_arc_membership _ _ (hp k)).mp (h.2 k)⟩,
      fun h => ⟨h.1, fun k => (unit_circle_open_arc_membership _ _ (hp k)).mpr (h.2 k)⟩⟩
  simpa only [hC,HB] using torus_box_counts_tendsto_uniform_of_fourier l μ H A HA

end
end ErdosT3

#print axioms ErdosT3.empirical_phase_box_tendsto
