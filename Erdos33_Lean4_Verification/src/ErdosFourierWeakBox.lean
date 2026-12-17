import ErdosFourierCounting
import ErdosPhaseWindow

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators ENNReal Topology

attribute [local instance] Real.fact_zero_lt_one
noncomputable section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

noncomputable def weakArc (p : ℝ) : Set UnitAddCircle :=
  (fun t : ℝ => (t:UnitAddCircle)) '' Ico p 1

theorem weak_arc_mem (p x : ℝ) (hp : 0 ≤ p) :
    (x:UnitAddCircle) ∈ weakArc p ↔ p ≤ Int.fract x := by
  constructor
  · rintro ⟨y,hy,he⟩
    have H₀ : y ∈ Ico (0:ℝ) (0+1) := ⟨hp.trans hy.1,by simpa using hy.2⟩
    have H₁ : Int.fract x ∈ Ico (0:ℝ) (0+1) := ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one x⟩
    have E := (AddCircle.coe_eq_coe_iff_of_mem_Ico H₀ H₁).mp (by simpa using he)
    exact E ▸ hy.1
  · intro hx
    exact ⟨Int.fract x,⟨hx,Int.fract_lt_one _⟩,AddCircle.coe_fract x⟩

theorem weak_arc_eq_open_add_endpoint (p : ℝ) :
    weakArc p =
      ((fun t : ℝ => (t:UnitAddCircle)) '' Ioo p 1) ∪
        (if p < 1 then ({(p:UnitAddCircle)} : Set UnitAddCircle) else ∅) := by
  by_cases hp : p < 1
  · rw [if_pos hp,weakArc]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rcases eq_or_lt_of_le hy.1 with h|h
      · exact Or.inr (by simp [← h])
      · exact Or.inl (mem_image_of_mem _ ⟨h,hy.2⟩)
    · rintro (⟨y,hy,rfl⟩|h)
      · exact mem_image_of_mem _ ⟨hy.1.le, hy.2⟩
      · rw [mem_singleton_iff.mp h]
        exact mem_image_of_mem _ ⟨le_rfl,hp⟩
  · rw [if_neg hp,union_empty,weakArc,Ico_eq_empty_of_le (le_of_not_gt hp),
      Ioo_eq_empty_of_le (le_of_not_gt hp)]

theorem weak_arc_measurable (p : ℝ) : MeasurableSet (weakArc p) := by
  rw [weak_arc_eq_open_add_endpoint]
  apply ((QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet).union
  split
  · exact measurableSet_singleton _
  · exact MeasurableSet.empty

theorem weak_arc_haar (p : ℝ) (hp : 0 ≤ p) :
    (volume : Measure UnitAddCircle) (weakArc p) = ENNReal.ofReal (1-p) := by
  rw [weak_arc_eq_open_add_endpoint]
  have H := unit_circle_open_arc_haar p hp
  split
  · let A : Set UnitAddCircle := (fun t : ℝ => (t:UnitAddCircle)) '' Ioo p 1
    let B : Set UnitAddCircle := {(p:UnitAddCircle)}
    change AddCircle.haarAddCircle (A ∪ B) = _
    have H0 := measure_union_le A B (μ := AddCircle.haarAddCircle)
    have HB : AddCircle.haarAddCircle B = 0 := unit_circle_haar_singleton _
    have HA : AddCircle.haarAddCircle A = ENNReal.ofReal (1-p) := H
    rw [HB,add_zero,HA] at H0
    apply le_antisymm H0
    rw [← HA]
    exact measure_mono Set.subset_union_left
  · rw [Set.union_empty]
    exact H

theorem weak_arc_null_frontier (p : ℝ) :
    (volume : Measure UnitAddCircle) (frontier (weakArc p)) = 0 := by
  let c : ℝ → UnitAddCircle := fun x => x
  have hC : IsClosed (c '' Icc p 1) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed
  have hcl : closure (weakArc p) ⊆ c '' Icc p 1 :=
    closure_minimal (image_mono Ico_subset_Icc_self) hC
  have ho : IsOpen (c '' Ioo p 1) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hs : frontier (weakArc p) ⊆ {c p} ∪ {c 1} := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hcl hx.1
    by_cases h₁ : y=p
    · simp [h₁]
    by_cases h₂ : y=1
    · simp [h₂]
    exfalso
    apply hx.2
    have hh := interior_mono (image_mono Ioo_subset_Ico_self :
      c '' Ioo p 1 ⊆ weakArc p)
    rw [ho.interior_eq] at hh
    exact hh (Set.mem_image_of_mem c (show y ∈ Ioo p 1 from ⟨lt_of_le_of_ne hy.1 (Ne.symm h₁),lt_of_le_of_ne hy.2 h₂⟩))
  apply measure_mono_null hs
  exact measure_union_null (unit_circle_haar_singleton (c p)) (unit_circle_haar_singleton (c 1))

noncomputable def fractionalWeakCount {d j : Type*} [Fintype d] (S : Finset j)
    (x : j → d → ℝ) (p : d → ℝ) : ℕ := by
  classical
  exact (S.filter fun a => ∀ i, p i ≤ Int.fract (x a i)).card

theorem empirical_phase_weak_box_tendsto {d j ι : Type*} [Fintype d] (l : Filter ι)
    (S : ι → Finset j) (hS : ∀ i, (S i).Nonempty)
    (x : ι → j → d → ℝ) (p : d → ℝ) (hp : ∀ k, 0≤p k)
    (hh : ∀ m : d → ℤ, m ≠ 0 →
      Tendsto (fun i => ((S i).card:ℝ)⁻¹ •
        ∑ a ∈ S i, phasor (2*Real.pi*(∑ k, (m k:ℝ)*x i a k))) l (𝓝 0)) :
    Tendsto (fun i => ((S i).card:ℝ≥0∞)⁻¹ * (fractionalWeakCount (S i) (x i) p:ℝ≥0∞)) l
      (𝓝 (∏ k, ENNReal.ofReal (1-p k))) := by
  classical
  let v (i : ι) (a : j) : UnitAddTorus d := fun k => x i a k
  let μ (i : ι) := empiricalProbability (S i) (hS i) (v i)
  have H (m : d → ℤ) (hm : m≠0) :
      Tendsto (fun i => ∫ q, UnitAddTorus.mFourier m q ∂(μ i : Measure _)) l (𝓝 0) := by
    convert hh m hm using 1
    ext i
    rw [empirical_probability_integral]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    exact torus_character_real_samples m (x i a)
  have HM : MeasurableSet (univ.pi (fun k => weakArc (p k))) :=
    MeasurableSet.univ_pi fun k => weak_arc_measurable (p k)
  have hC (i : ι) : (μ i : Measure _) (univ.pi (fun k => weakArc (p k))) =
      ((S i).card:ℝ≥0∞)⁻¹ * (fractionalWeakCount (S i) (x i) p:ℝ≥0∞) := by
    rw [empirical_probability_event _ _ _ _ HM]
    congr 2
    unfold fractionalWeakCount
    congr 1
    ext a
    simp only [Finset.mem_filter,Set.mem_pi,mem_univ,true_implies]
    exact ⟨fun h => ⟨h.1, fun k => (weak_arc_mem _ _ (hp k)).mp (h.2 k)⟩,
      fun h => ⟨h.1, fun k => (weak_arc_mem _ _ (hp k)).mpr (h.2 k)⟩⟩
  simpa only [hC,weak_arc_haar _ (hp _)] using
    torus_box_counts_tendsto_uniform_of_fourier l μ H (fun k => weakArc (p k))
      (fun k => weak_arc_null_frontier (p k))


theorem sqrt_nat_fract (z : ℕ) :
    Int.fract (Real.sqrt z) = Real.sqrt z - (z.sqrt:ℝ) := by
  have H := sqrt_integer_remainder_bounds z
  have HH : ⌊Real.sqrt z⌋ = (z.sqrt:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [H.1,H.2]
  rw [Int.fract,HH,Int.cast_natCast]

/-- At equality the old interval does not cover the target: the block
    uses a strict width test. This is the exact weak event used for lacunae. -/
theorem old_square_window_missing_iff (z w : ℕ) (hz : 0 < z) :
    (¬ ∃ j : ℕ, j^2 ≤ z ∧ z-j^2 < w) ↔
      (w:ℝ)/(Real.sqrt z+(z.sqrt:ℝ)) ≤ Int.fract (Real.sqrt z) := by
  rw [sqrt_ramp_threshold z w hz, sqrt_nat_fract,not_lt]

noncomputable def fractionalMovingWeakCount {d j : Type*} [Fintype d] (S : Finset j)
    (x q : j → d → ℝ) : ℕ := by
  classical
  exact (S.filter fun a => ∀ i, q a i ≤ Int.fract (x a i)).card

theorem moving_weak_box_squeeze {d j : Type*} [Fintype d] (S : Finset j)
    (x q : j → d → ℝ) (l u : d → ℝ)
    (H : ∀ a ∈ S, ∀ i, l i ≤ q a i ∧ q a i ≤ u i) :
    fractionalWeakCount S x u ≤ fractionalMovingWeakCount S x q ∧
      fractionalMovingWeakCount S x q ≤ fractionalWeakCount S x l := by
  classical
  unfold fractionalWeakCount fractionalMovingWeakCount
  constructor <;> apply Finset.card_le_card
  · intro a ha
    have H₀ := mem_filter.mp ha
    exact mem_filter.mpr ⟨H₀.1,fun i => (H a H₀.1 i).2.trans (H₀.2 i)⟩
  · intro a ha
    have H₀ := mem_filter.mp ha
    exact mem_filter.mpr ⟨H₀.1,fun i => (H a H₀.1 i).1.trans (H₀.2 i)⟩

end
end ErdosT3
