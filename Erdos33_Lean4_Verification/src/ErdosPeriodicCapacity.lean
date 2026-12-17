import ErdosPeriodicMass
import ErdosGapTwoCapacity
import ErdosSaturation
import ErdosCentered
import ErdosAbstractOptimality

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

theorem window_as_int (m g : ℕ) [NeZero m] (S Q : Finset (ZMod m))
    (h : everyRootWindow m S Q g) :
    ∀ t : ℤ, ∀ q ∈ Q, ∃ i : ℕ, i < g ∧ q-(((t+i : ℤ):ZMod m)^2) ∈ S := by
  intro t q hq
  let T : ℕ := (t:ZMod m).val
  obtain ⟨j,hj,hJ,hE⟩ := h q hq T
  have H : j=T+(j-T) := by omega
  have HE : (j:ZMod m)=((t+(j-T:ℕ):ℤ):ZMod m) := by
    conv_lhs => rw [H]
    push_cast
    rw [show (T:ZMod m)=(t:ZMod m) from ZMod.natCast_zmod_val _]
  refine ⟨j-T,by omega,?_⟩
  rw [← HE]
  exact hE

theorem window_one_gap (m : ℕ) [NeZero m] (S Q : Finset (ZMod m)) (h : everyRootWindow m S Q 1) :
    ∀ q ∈ Q, ∀ t : ZMod m, q-t^2 ∈ S := by
  intro q hq t
  obtain ⟨j,hlo,hhi,hJ⟩ := h q hq t.val
  have he : j=t.val := by omega
  simpa only [eligibleRoot,he,ZMod.natCast_zmod_val] using hJ

theorem window_two_gap (m : ℕ) [NeZero m] (S Q : Finset (ZMod m)) (h : everyRootWindow m S Q 2) :
    ∀ t : ZMod m, Q ⊆ shift S (t^2) ∪ shift S ((t+1)^2) := by
  intro t q hq
  obtain ⟨j,hlo,hhi,hJ⟩ := h q hq t.val
  have he : j=t.val ∨ j=t.val+1 := by omega
  rcases he with h|h
  · exact mem_union_left _ (mem_shift.mpr (by simpa only [eligibleRoot,h,ZMod.natCast_zmod_val] using hJ))
  · exact mem_union_right _ (mem_shift.mpr (by
      simpa only [eligibleRoot,h,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one] using hJ))

noncomputable def targetFraction (m : ℕ) (Q : Finset (ZMod m)) : ℝ := (Q.card:ℝ)/m

noncomputable def slotLoad (m g : ℕ) (S : Finset (ZMod m)) : ℝ := (g:ℝ)*S.card/m

theorem periodic_gap_arithmetic (m g : ℕ) [NeZero m] (S Q : Finset (ZMod m))
    (hw : everyRootWindow m S Q g) :
    (g=1 → targetFraction m Q^3 ≤ slotLoad m g S^4) ∧
    (g=2 → targetFraction m Q≤ slotLoad m g S ∧
      targetFraction m Q≤ slotLoad m g S/2+(slotLoad m g S)^2) ∧
    (3≤ g → targetFraction m Q≤ 3*slotLoad m g S/4) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hc : (Q.card:ℝ) ≤ ((g/2+1:ℕ):ℝ)*S.card := by
    exact_mod_cast centered_window_capacity m g Q S (window_as_int m g S Q hw)
  constructor
  · intro hg
    subst g
    have H : (m:ℝ)*Q.card^3≤(S.card:ℝ)^4 := by
      exact_mod_cast gap_one_capacity m Q S (window_one_gap m S Q hw)
    unfold targetFraction slotLoad
    rw [Nat.cast_one,one_mul,div_pow,div_pow]
    apply (div_le_div_iff₀ (pow_pos hm 3) (pow_pos hm 4)).2
    have HH := mul_le_mul_of_nonneg_right H (pow_nonneg hm.le 3)
    nlinarith only [HH]
  constructor
  · intro hg
    subst g
    have H : (Q.card:ℝ)*m ≤ (S.card:ℝ)*m+4*(S.card:ℝ)^2 := by
      exact_mod_cast gap_two_capacity Q S (window_two_gap m S Q hw)
    unfold targetFraction slotLoad
    rw [Nat.cast_ofNat]
    constructor
    · apply (div_le_div_iff_of_pos_right hm).2
      norm_num at hc
      exact hc
    · rw [div_pow,div_div]
      have HE : (2*(S.card:ℝ))/(m*2)+(2*(S.card:ℝ))^2/(m:ℝ)^2 =
          ((S.card:ℝ)*m+4*(S.card:ℝ)^2)/(m:ℝ)^2 := by field_simp [hm.ne'] <;> ring
      rw [HE]
      apply (div_le_div_iff₀ hm (pow_pos hm 2)).2
      exact (by have HH := mul_le_mul_of_nonneg_right H hm.le; nlinarith only [HH])
  · intro hg
    have HF : ((g/2+1:ℕ):ℝ)≤ 3*(g:ℝ)/4 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).2
      exact_mod_cast (show (g/2+1)*4≤ 3*g by omega)
    have H := hc.trans (mul_le_mul_of_nonneg_right HF (Nat.cast_nonneg _))
    unfold targetFraction slotLoad
    have HE : 3*((g:ℝ)*S.card/m)/4=(3*(g:ℝ)/4*S.card)/m := by ring
    rw [HE]
    exact div_le_div_of_nonneg_right H hm.le

/-- Arithmetic terms may not be omitted in the equality argument.
    This version derives all three capacity hypotheses from root windows
    and forces the exact residue-class structure when the scalar
    phase-product equation is at the optimum. -/
theorem periodic_price_optimum {ι : Type*} (I : Finset ι) (m : ℕ) [NeZero m]
    (S Q : ι → Finset (ZMod m)) (g : ι → ℕ) (r q C : ℝ)
    (hI : I.Nonempty) (hr : 1 < r) (hz : optPoly r=0) (hq : 1 < q)
    (hS : ∀ i ∈ I, (S i).Nonempty) (hG : ∀ i ∈ I, 1≤ g i)
    (hW : ∀ i ∈ I, everyRootWindow m (S i) (Q i) (g i))
    (hU : I.biUnion Q = Finset.univ)
    (hA : ∀ i ∈ I, 2*slotLoad m (g i) (S i)*Real.sqrt (q^2-1)<C)
    (hE : ∏ i ∈ I, (1-(2*slotLoad m (g i) (S i)*Real.sqrt (q^2-1))/C)=1/q) :
    SquareResidual.constant r ≤ C ∧
      (C=SquareResidual.constant r → q=r^2 ∧ I.card=2 ∧
        ∀ i ∈ I, g i=2 ∧ m=4*(S i).card ∧ (Q i).card=2*(S i).card ∧
          ∃ a : ZMod m, S i=(range (S i).card).image (fun j => a+((4*j : ℕ):ZMod m)) ∧
            Q i=S i∪shift (S i) 1) := by
  classical
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have HC : m ≤ ∑ i ∈ I, (Q i).card := by
    have H := Finset.card_biUnion_le (s:=I) (t:=Q)
    rwa [hU,card_univ,ZMod.card] at H
  have HC' : 1≤∑ i ∈ I, targetFraction m (Q i) := by
    unfold targetFraction
    rw [← Finset.sum_div]
    exact (le_div_iff₀ hm).2 (by simpa only [one_mul] using
      (show (m:ℝ)≤∑ i ∈ I, ((Q i).card:ℝ) by exact_mod_cast HC))
  have CM (i : ι) (hi : i ∈ I) := periodic_gap_arithmetic m (g i) (S i) (Q i) (hW i hi)
  obtain ⟨H,HE⟩ := abstract_heterogeneous_residual_optimum I g
    (fun i => slotLoad m (g i) (S i)) (fun i => targetFraction m (Q i)) r q C
    hI hr hz hq
    (fun i hi => div_pos (mul_pos (by exact_mod_cast (hG i hi)) (by exact_mod_cast (hS i hi).card_pos)) hm)
    (fun i _ => by unfold targetFraction; positivity)
    HC' hG (fun i hi => (CM i hi).1) (fun i hi => (CM i hi).2.1) (fun i hi => (CM i hi).2.2)
    hA hE
  refine ⟨H,fun h => ?_⟩
  obtain ⟨Hq,Hcard,HH⟩ := HE h
  refine ⟨Hq,Hcard,fun i hi => ?_⟩
  obtain ⟨hg,hy,hB⟩ := HH i hi
  unfold slotLoad at hy
  unfold targetFraction at hB
  have ha := (div_eq_iff hm.ne').mp hy
  have hb := (div_eq_iff hm.ne').mp hB
  rw [hg] at ha
  have ha' : (m:ℝ)=4*((S i).card:ℝ) := by linarith only [ha]
  have hb' : ((Q i).card:ℝ)=2*((S i).card:ℝ) := by linarith only [hb,ha']
  have hm' : m=4*(S i).card := by exact_mod_cast ha'
  have hq' : (Q i).card=2*(S i).card := by exact_mod_cast hb'
  have HW := hW i hi
  rw [hg] at HW
  exact ⟨hg,hm',hq',gap_two_single_residue_class (Q i) (S i) (hS i hi) hm' (window_two_gap m (S i) (Q i) HW) hq'⟩

end ErdosT3
