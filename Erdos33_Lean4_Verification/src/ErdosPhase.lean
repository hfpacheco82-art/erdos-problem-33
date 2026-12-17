import ErdosMoments

namespace ErdosT3

open Set Finset
open scoped BigOperators

noncomputable def phaseInv {ι : Type*} (I : Finset ι) (a : ι → ℝ) (x : ℝ) : ℝ :=
  ∏ i ∈ I, (1-a i*x)

theorem phaseInv_strictAnti {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (hI : I.Nonempty) (ha : ∀ i ∈ I, 0<a i) (M : ℝ) (hM : 0<M)
    (hupper : ∀ i ∈ I, a i≤M) : StrictAntiOn (phaseInv I a) (Ioo 0 M⁻¹) := by
  intro x hx y hy hxy
  unfold phaseInv
  apply prod_lt_prod_of_nonempty _ _ hI
  · intro i hi
    have H := mul_le_mul_of_nonneg_right (hupper i hi) hy.1.le
    have H' : M*y < 1 := by
      have hh := (lt_div_iff₀ hM).mp (show y < 1/M by simpa [one_div] using hy.2)
      simpa [mul_comm] using hh
    linarith
  · intro i hi
    have := mul_lt_mul_of_pos_left hxy (ha i hi)
    linarith

theorem heterogeneous_unique_phase {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (hI : I.Nonempty) (ha : ∀ i ∈ I, 0<a i) (q : ℝ) (hq : 1<q) :
    ∃! C : ℝ, (∀ i ∈ I, a i<C) ∧ (∏ i ∈ I,(1-a i/C)) = 1/q := by
  obtain ⟨j,hj,Hj⟩ := exists_max_image I a hI
  let M := a j
  have hm : 0<M := ha j hj
  have hL : 0 < M⁻¹ := inv_pos.mpr hm
  have hqc : 0<q := by linarith
  have hqr : (1:ℝ)/q < 1 := (div_lt_one hqc).2 hq
  have hqr0 : 0 < (1:ℝ)/q := by positivity
  have hC : Continuous (phaseInv I a) := continuous_finset_prod _ (fun i _ => by fun_prop)
  have he0 : phaseInv I a 0 = 1 := by simp [phaseInv]
  have heM : phaseInv I a M⁻¹ = 0 := by
    apply prod_eq_zero_iff.mpr
    refine ⟨j,hj,?_⟩
    change 1-M*M⁻¹=0
    rw [mul_inv_cancel₀ (ne_of_gt hm),sub_self]
  have iv := intermediate_value_Icc' hL.le hC.continuousOn
    (show (1:ℝ)/q ∈ Icc (phaseInv I a M⁻¹) (phaseInv I a 0) by rw [he0,heM]; exact ⟨hqr0.le,hqr.le⟩)
  obtain ⟨x, ⟨hl,hu⟩,hx⟩ := iv
  have hl' : 0<x := lt_of_le_of_ne hl (by intro h; rw [← h,he0] at hx; linarith)
  have hu' : x<M⁻¹ := lt_of_le_of_ne hu (by intro h; rw [h,heM] at hx; linarith)
  have hM' : M<x⁻¹ := by
    have hn := (lt_div_iff₀ hm).mp (show x < 1/M by simpa [one_div] using hu')
    exact (lt_div_iff₀ hl').mpr (by simpa [mul_comm] using hn) |>.trans_le (by rw [one_div])
  refine ⟨x⁻¹, ⟨fun i hi => (Hj i hi).trans_lt hM', ?_⟩, ?_⟩
  · simpa only [phaseInv, div_eq_mul_inv, inv_inv] using hx
  · rintro C ⟨hc,he⟩
    have hmC := hc j hj
    have hc0 : 0<C := hm.trans hmC
    have hi0 := inv_pos.mpr hc0
    have hi1 : C⁻¹ < M⁻¹ := (inv_lt_inv₀ hc0 hm).2 hmC
    have hh : phaseInv I a C⁻¹ = 1/q := by simpa only [phaseInv,div_eq_mul_inv] using he
    have H := (phaseInv_strictAnti I a hI ha M hm Hj).injOn
      (show C⁻¹ ∈ Ioo 0 M⁻¹ from ⟨hi0,hi1⟩)
      (show x ∈ Ioo 0 M⁻¹ from ⟨hl',hu'⟩) (hh.trans hx.symm)
    rw [← H,inv_inv]

theorem heterogeneous_peak_optimal {ι : Type*} (I : Finset ι) (a p : ι → ℝ)
    (hI : I.Nonempty) (ha : ∀ i ∈ I, 0<a i) (C D : ℝ)
    (hC : ∀ i ∈ I, a i<C) (hp : ∀ i ∈ I, a i<p i)
    (hD : ∀ i ∈ I, p i≤D)
    (hE : (∏ i ∈ I,(1-a i/p i)) = ∏ i ∈ I,(1-a i/C)) : C ≤ D := by
  by_contra! h
  have H := Finset.prod_lt_prod_of_nonempty (s := I)
    (f := fun i => 1-a i/p i) (g := fun i => 1-a i/C)
    (fun i hi => sub_pos.mpr ((div_lt_one ((ha i hi).trans (hp i hi))).mpr (hp i hi)))
    (fun i hi => by
      have H' := div_lt_div_of_pos_left (ha i hi) ((ha i hi).trans (hp i hi)) ((hD i hi).trans_lt h)
      linarith) hI
  linarith

theorem heterogeneous_ratio_realization {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (hI : I.Nonempty) (ha : ∀ i ∈ I, 0<a i) (C q : ℝ)
    (hC : ∀ i ∈ I, a i<C)
    (hE : (∏ i ∈ I,(1-a i/C)) = 1/q) :
    ∃ r : ι → ℝ, (∀ i ∈ I, 1<r i ∧ C=a i+C/r i) ∧ (∏ i ∈ I,r i)=q := by
  let r := fun i => (1-a i/C)⁻¹
  have hC0 : 0<C := by obtain ⟨i,hi⟩ := hI; exact (ha i hi).trans (hC i hi)
  refine ⟨r,?_,?_⟩
  · intro i hi
    have hpos : 0<1-a i/C := sub_pos.mpr ((div_lt_one hC0).mpr (hC i hi))
    have hlt : 1-a i/C<1 := by linarith [div_pos (ha i hi) hC0]
    refine ⟨(one_lt_inv₀ hpos).2 hlt, ?_⟩
    change C=a i+C/(1-a i/C)⁻¹
    rw [div_inv_eq_mul]
    field_simp [ne_of_gt hC0]
  · unfold r
    rw [Finset.prod_inv_distrib, hE, one_div, inv_inv]

#print axioms heterogeneous_unique_phase
#print axioms heterogeneous_peak_optimal
#print axioms heterogeneous_ratio_realization
end ErdosT3
