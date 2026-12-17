import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace ErdosT3
open Filter Set
open scoped Topology

theorem bounded_functionals_tendsto_of_dense_span {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ι : Type*} (l : Filter ι)
    (F : ι → E →L[ℂ] ℂ) (A : E →L[ℂ] ℂ) (S : Set E)
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (B : ℝ) (hB : 0 ≤ B) (hF : ∀ᶠ i in l, ‖F i‖ ≤ B)
    (hA : ‖A‖ ≤ B)
    (h : ∀ s ∈ S, Tendsto (fun i => F i s) l (𝓝 (A s))) :
    ∀ x, Tendsto (fun i => F i x) l (𝓝 (A x)) := by
  have H (s : E) (hs : s ∈ Submodule.span ℂ S) : Tendsto (fun i => F i s) l (𝓝 (A s)) := by
    induction hs using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0:ℂ)))
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul c x _ hx => simpa only [map_smul] using (tendsto_const_nhds (x := c)).smul hx
  intro x
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(4*(B+1))
  have hd : 0<δ := by dsimp [δ]; positivity
  have hx : x ∈ closure (↑(Submodule.span ℂ S) : Set E) := by
    change x ∈ (Submodule.span ℂ S).topologicalClosure
    rw [hS]; trivial
  obtain ⟨y,hy,hyx⟩ := Metric.mem_closure_iff.mp hx δ hd
  have E := (Metric.tendsto_nhds.mp (H y hy)) (ε/2) (by positivity)
  have hyx' : ‖x-y‖ < δ := by simpa [dist_eq_norm] using hyx
  have hh : B*δ < ε/4 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0<4*(B+1))).2
    nlinarith
  filter_upwards [hF,E] with i hi hey
  rw [dist_eq_norm] at hey ⊢
  have hl : ‖F i x-F i y‖ ≤ B*δ := by
    rw [← map_sub]
    exact ((F i).le_opNorm _).trans (mul_le_mul hi hyx'.le (norm_nonneg _) hB)
  have hr : ‖A y-A x‖ ≤ B*δ := by
    rw [norm_sub_rev,← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul hA hyx'.le (norm_nonneg _) hB)
  have Eq : F i x-A x = (F i x-F i y+(F i y-A y))+(A y-A x) := by ring
  rw [Eq]
  exact ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans_lt (by linarith)

theorem torus_functionals_tendsto_of_fourier {d : Type*} [Fintype d] {ι : Type*}
    (l : Filter ι) (F : ι → C(UnitAddTorus d, ℂ) →L[ℂ] ℂ)
    (A : C(UnitAddTorus d, ℂ) →L[ℂ] ℂ)
    (B : ℝ) (hB : 0≤B) (hF : ∀ᶠ i in l, ‖F i‖≤B) (hA : ‖A‖≤B)
    (h : ∀ n : d → ℤ, Tendsto (fun i => F i (UnitAddTorus.mFourier n)) l
      (𝓝 (A (UnitAddTorus.mFourier n)))) :
    ∀ x, Tendsto (fun i => F i x) l (𝓝 (A x)) :=
  bounded_functionals_tendsto_of_dense_span l F A _ UnitAddTorus.span_mFourier_closure_eq_top
    B hB hF hA (by rintro _ ⟨n,rfl⟩; exact h n)

end ErdosT3
#print axioms ErdosT3.bounded_functionals_tendsto_of_dense_span
#print axioms ErdosT3.torus_functionals_tendsto_of_fourier

namespace ErdosT3

open MeasureTheory Filter Set
open scoped Topology

noncomputable def torusProbabilityFunctional {d : Type*} [Fintype d]
    (μ : ProbabilityMeasure (UnitAddTorus d)) : C(UnitAddTorus d, ℂ) →L[ℂ] ℂ :=
  let I : C(UnitAddTorus d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂(μ : Measure (UnitAddTorus d))
      map_add' := fun f g => integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f }
  I.mkContinuous 1 (fun f => by
    simp only [one_mul]
    change ‖∫ x, f x ∂(μ : Measure (UnitAddTorus d))‖ ≤ ‖f‖
    have H := norm_integral_le_integral_norm (μ := (μ : Measure (UnitAddTorus d))) (f := f)
    apply H.trans
    have hi : Integrable f (μ : Measure (UnitAddTorus d)) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_mono hi.norm (integrable_const _) (fun x => f.norm_coe_le_norm x)).trans_eq (by simp))

theorem torusProbabilityFunctional_bound {d : Type*} [Fintype d]
    (μ : ProbabilityMeasure (UnitAddTorus d)) : ‖torusProbabilityFunctional μ‖ ≤ 1 := by
  unfold torusProbabilityFunctional
  apply LinearMap.mkContinuous_norm_le _ zero_le_one

theorem torus_probability_tendsto_of_fourier {d : Type*} [Fintype d] {ι : Type*}
    (l : Filter ι) (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (ν : ProbabilityMeasure (UnitAddTorus d))
    (h : ∀ n : d → ℤ, Tendsto (fun i => ∫ x, UnitAddTorus.mFourier n x ∂(μ i : Measure _)) l
      (𝓝 (∫ x, UnitAddTorus.mFourier n x ∂(ν : Measure _)))) :
    Tendsto μ l (𝓝 ν) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  exact torus_functionals_tendsto_of_fourier l (fun i => torusProbabilityFunctional (μ i))
    (torusProbabilityFunctional ν) 1 zero_le_one
    (Filter.Eventually.of_forall fun i => torusProbabilityFunctional_bound (μ i))
    (torusProbabilityFunctional_bound ν) h f.toContinuousMap

end ErdosT3
#print axioms ErdosT3.torus_probability_tendsto_of_fourier
