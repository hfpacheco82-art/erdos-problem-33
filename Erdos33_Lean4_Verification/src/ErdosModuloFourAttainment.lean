import ErdosPhysicalOptimality

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

private theorem residue_pair_fits : ∀ a x t : ZMod 4,
    x=a ∨ x=a+1 → x-t^2=a ∨ x-(t+1)^2=a := by decide

private theorem paired_gap (a : ZMod 4) :
    everyRootWindow 4 {a} {a,a+1} 2 := by
  intro x hx t
  have HX : x=a ∨ x=a+1 := by simpa using hx
  rcases residue_pair_fits a x (t:ZMod 4) HX with h|h
  · exact ⟨t,by omega,by omega,by simpa [eligibleRoot] using h⟩
  · exact ⟨t+1,by omega,by omega,by simpa [eligibleRoot,Nat.cast_succ] using h⟩

private theorem paired_gap_minimum (a : ZMod 4) :
    ¬ everyRootWindow 4 {a} {a,a+1} (2-1) := by
  intro H
  obtain ⟨t,h₁,h₂,he⟩ := H a (by simp) 1
  have h : t=1 := by omega
  have HH : a-(1:ZMod 4)=a := by simpa [eligibleRoot,h] using he
  have h0 := sub_eq_self.mp HH
  exact (by decide : (1:ZMod 4)≠0) h0

def pairedFamily (a : ZMod 4) : PeriodicFamily 4 where
  S := {a}
  Q := {a,a+1}
  g := 2
  gap_pos := by decide
  gap_le := by decide
  window := paired_gap a
  minimum := paired_gap_minimum a
  nonempty := Finset.singleton_nonempty _

noncomputable def fourCycle (s : ℝ) (hs : 1 < s) : PeriodicCycle 4 2 (s^2) where
  hr := by decide
  hq := by nlinarith only [hs,sq_nonneg (s-1)]
  F i := pairedFamily (if i=0 then 0 else 2)
  θ i := if i=0 then 1 else s
  pos := by intro i; split_ifs <;> linarith
  ordered := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h ⊢
    exact hs
  seam := by
    norm_num
    nlinarith only [mul_pos (show 0 < s by linarith) (show 0 < s-1 by linarith)]

theorem four_cycle_cover_residues (s : ℝ) (hs : 1 < s) :
    ∀ a : ZMod 4, ∃ i : Fin 2, a∈((fourCycle s hs).F i).Q := by
  unfold fourCycle
  simp only [pairedFamily]
  decide

theorem four_cycle_attainment (s : ℝ) (hs : 1 < s) (seed : Finset ℕ) :
    limsup ((fourCycle s hs).asOrdered seed).ratio atTop=SquareResidual.constant s := by
  let P := fourCycle s hs
  let κ := Real.sqrt (s^4-1)
  have he : Real.sqrt ((s^2)^2-1)=κ := by dsimp [κ]; rw [show (s^2)^2=s^4 by ring]
  have hM0 : P.phaseMass 0=κ := by
    unfold PeriodicCycle.phaseMass slotLoad PeriodicCycle.phase P
    rw [he]
    norm_num [fourCycle,pairedFamily]
  have hM1 : P.phaseMass 1=κ := by
    unfold PeriodicCycle.phaseMass slotLoad PeriodicCycle.phase P
    rw [he]
    norm_num [fourCycle,pairedFamily]
  have ht0 : P.phaseScale 0=1 := by norm_num [PeriodicCycle.phaseScale,PeriodicCycle.phase,P,fourCycle]
  have ht1 : P.phaseScale 1=s := by norm_num [PeriodicCycle.phaseScale,PeriodicCycle.phase,P,fourCycle]
  have hp0 : cyclePeak 2 (s^2) P.phaseMass P.phaseScale 0=SquareResidual.constant s := by
    unfold cyclePeak
    rw [Finset.sum_range_succ,Finset.sum_range_one]
    norm_num [hM0,hM1,ht0,ht1]
    change (κ+κ*s)/(s^2-1)+κ = s*κ/(s-1)
    field_simp [show s^2-1 ≠0 by nlinarith only [hs,sq_nonneg (s-1)],show s-1≠0 by linarith] <;> ring
  have hp1 : cyclePeak 2 (s^2) P.phaseMass P.phaseScale 1=SquareResidual.constant s := by
    unfold cyclePeak
    rw [Finset.sum_range_succ,Finset.sum_range_one]
    norm_num [hM0,hM1,ht0,ht1,Finset.sum_range_succ,Finset.sum_range_one]
    change ((κ+κ*s)/(s^2-1)+(κ+κ*s))/s = s*κ/(s-1)
    field_simp [show s^2-1 ≠0 by nlinarith only [hs,sq_nonneg (s-1)],show s-1≠0 by linarith,show s≠0 by linarith] <;> ring
  obtain ⟨_,⟨i,hi,H⟩,_⟩ := P.physical_peak_price seed
  have HI : i=0 ∨ i=1 := by omega
  rcases HI with rfl|rfl
  · exact H.symm.trans hp0
  · exact H.symm.trans hp1

end ErdosT3
