import ErdosFourierHaar

namespace ErdosT3

open MeasureTheory Set
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one

theorem unit_circle_chart_injective :
    Set.InjOn (fun t : ℝ => (t : UnitAddCircle)) (Ioc 0 1) := by
  intro x hx y hy h
  have hx' : x ∈ Ioc (0:ℝ) (0+1) := by simpa using hx
  have hy' : y ∈ Ioc (0:ℝ) (0+1) := by simpa using hy
  exact congrArg Subtype.val
    ((AddCircle.equivIoc (1:ℝ) 0).symm.injective
      (show (AddCircle.equivIoc (1:ℝ) 0).symm ⟨x,hx'⟩ =
        (AddCircle.equivIoc (1:ℝ) 0).symm ⟨y,hy'⟩ from h))

theorem unit_circle_chart_haar (S : Set ℝ) (hS : S ⊆ Ioc 0 1)
    (hM : MeasurableSet ((fun x : ℝ => (x : UnitAddCircle)) '' S)) :
    AddCircle.haarAddCircle ((fun x : ℝ => (x : UnitAddCircle)) '' S) = volume S := by
  have E : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [← E, AddCircle.add_projection_respects_measure 1 0 hM, zero_add]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,hp⟩
    obtain ⟨y,hy,he⟩ := hx
    exact (unit_circle_chart_injective (hS hy) hp he) ▸ hy
  · intro hx
    exact ⟨mem_image_of_mem _ hx,hS hx⟩

theorem unit_circle_haar_singleton (q : UnitAddCircle) :
    AddCircle.haarAddCircle ({q} : Set UnitAddCircle) = 0 := by
  have H := AddCircle.coe_image_Ioc_eq (1:ℝ) (0:ℝ)
  obtain ⟨x,hx,he⟩ : ∃ x ∈ Ioc (0:ℝ) 1, (x:UnitAddCircle) = q := by
    have H₀ : q ∈ ((fun x : ℝ => (x : UnitAddCircle)) '' Ioc (0:ℝ) (0+1)) :=
      H.symm ▸ (mem_univ q)
    simpa only [zero_add,mem_image] using H₀
  rw [← he, ← image_singleton]
  simpa using unit_circle_chart_haar ({x} : Set ℝ) (singleton_subset_iff.mpr hx)
    (by rw [image_singleton]; exact measurableSet_singleton _)

theorem unit_circle_open_arc_haar (p : ℝ) (hp : 0≤p) :
    AddCircle.haarAddCircle ((fun x : ℝ => (x : UnitAddCircle)) '' Ioo p 1) =
      ENNReal.ofReal (1-p) := by
  rw [unit_circle_chart_haar]
  · exact Real.volume_Ioo
  · exact fun _ hx => ⟨hp.trans_lt hx.1,hx.2.le⟩
  · exact (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet

theorem unit_circle_open_arc_null_frontier (p : ℝ) :
    AddCircle.haarAddCircle (frontier ((fun x : ℝ => (x : UnitAddCircle)) '' Ioo p 1)) = 0 := by
  let c : ℝ → UnitAddCircle := fun x => x
  have hC : IsClosed (c '' Icc p 1) :=
    (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed
  have hcl : closure (c '' Ioo p 1) ⊆ c '' Icc p 1 :=
    closure_minimal (image_mono Ioo_subset_Icc_self) hC
  have ho : IsOpen (c '' Ioo p 1) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hs : frontier (c '' Ioo p 1) ⊆ {c p} ∪ {c 1} := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hcl hx.1
    by_cases h₁ : y=p
    · simp [h₁]
    by_cases h₂ : y=1
    · simp [h₂]
    exfalso
    apply hx.2
    rw [ho.interior_eq]
    exact mem_image_of_mem _ ⟨lt_of_le_of_ne hy.1 (Ne.symm h₁),lt_of_le_of_ne hy.2 h₂⟩
  apply measure_mono_null hs
  exact measure_union_null (unit_circle_haar_singleton (c p)) (unit_circle_haar_singleton (c 1))

theorem unit_circle_open_arc_membership (p x : ℝ) (hp : 0≤p) :
    (x:UnitAddCircle) ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Ioo p 1 ↔ p < Int.fract x := by
  constructor
  · rintro ⟨y,hy,he⟩
    have H₀ : y ∈ Ico (0:ℝ) (0+1) := ⟨(hp.trans hy.1.le), by simpa using hy.2⟩
    have H₁ : Int.fract x ∈ Ico (0:ℝ) (0+1) := ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one x⟩
    have E := (AddCircle.coe_eq_coe_iff_of_mem_Ico H₀ H₁).mp (by simpa using he)
    exact E ▸ hy.1
  · intro hx
    exact ⟨Int.fract x,⟨hx,Int.fract_lt_one _⟩,AddCircle.coe_fract x⟩

end ErdosT3

#print axioms ErdosT3.unit_circle_open_arc_haar
#print axioms ErdosT3.unit_circle_open_arc_null_frontier
#print axioms ErdosT3.unit_circle_open_arc_membership
