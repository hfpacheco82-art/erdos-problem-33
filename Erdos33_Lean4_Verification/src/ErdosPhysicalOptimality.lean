import ErdosPeriodicOrdered

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

namespace PeriodicCycle

variable {m r : ℕ} {q : ℝ} (P : PeriodicCycle m r q)

noncomputable def phaseScale (i : ℕ) : ℝ := P.θ (P.phase i)
noncomputable def phaseMass (i : ℕ) : ℝ :=
  2*slotLoad m (P.F (P.phase i)).g (P.F (P.phase i)).S * Real.sqrt (q^2-1)

theorem weight_error [NeZero m] :
    ∃ E : ℝ, ∀ k i : ℕ, i < r →
      |(P.blk (r*k+i)).card-(P.phaseMass i*P.phaseScale i)*q^k|≤ E := by
  classical
  have H (i : Fin r) := family_mass_all_error (P.F i) q (P.θ i) P.hq (P.pos i)
  choose E h₀ hE using H
  refine ⟨∑ i : Fin r, E i,?_⟩
  intro k i hi
  let j : Fin r := ⟨i,hi⟩
  have hj : P.phase i=j := Fin.ext (Nat.mod_eq_of_lt hi)
  have HB : P.blk (r*k+i)=familyBlock (P.F j) q (P.θ j) k := P.blk_phase k j
  rw [HB,phaseMass,phaseScale,hj]
  exact (hE j k).trans (Finset.single_le_sum (fun p _ => h₀ p) (Finset.mem_univ _))

theorem phase_mass_positive [NeZero m] (i : ℕ) : 0 < P.phaseMass i := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hG : 0 < ((P.F (P.phase i)).g:ℝ) := by exact_mod_cast (P.F (P.phase i)).gap_pos
  have hS : 0 < ((P.F (P.phase i)).S.card:ℝ) := by exact_mod_cast (P.F (P.phase i)).nonempty.card_pos
  have hQ : 1 < q := P.hq
  unfold phaseMass slotLoad
  exact mul_pos (mul_pos (by norm_num) (div_pos (mul_pos hG hS) hm))
    (Real.sqrt_pos.mpr (by nlinarith only [hQ,sq_nonneg (q-1)]))

theorem physical_peak_price [NeZero m] (seed : Finset ℕ) :
    let a := P.phaseMass
    let t := P.phaseScale
    let peak := cyclePeak r q a t
    let C := limsup (P.asOrdered seed).ratio atTop
    (∀ i < r, a i < peak i ∧ peak i≤ C) ∧ (∃ i < r, peak i=C) ∧
    (∏ i ∈ range r, (1-a i/(peak i)))=1/q := by
  dsimp only
  have Hpos (i : ℕ) (_ : i < r) : 0 < P.phaseScale i := P.pos (P.phase i)
  have Hmass (i : ℕ) (_ : i < r) : 0 < P.phaseMass i := P.phase_mass_positive i
  obtain ⟨E,HE⟩ := P.weight_error
  obtain ⟨C,hmax,hach,hlim,hprod⟩ := ordered_cycle_peak_bridge (P.asOrdered seed) r P.hr q E P.hq
    P.phaseMass P.phaseScale Hmass Hpos HE
    (fun i => by
      have Hj : P.phase i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simpa only [asOrdered,phaseScale,Hj] using P.lo_scale i)
    (fun i => by
      have Hj : P.phase i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simpa only [asOrdered,phaseScale,Hj] using P.hi_scale i)
  rw [hlim]
  exact ⟨fun i hi => ⟨cycle_peak_above_mass r q P.hq _ _ Hmass Hpos i hi,hmax i hi⟩,hach,hprod⟩

theorem physical_periodic_class_cost [NeZero m] (seed : Finset ℕ)
    (s : ℝ) (hs : 1 < s) (hz : optPoly s=0)
    (hu : ∀ a : ZMod m, ∃ i : Fin r, a∈(P.F i).Q) :
    let C := limsup (P.asOrdered seed).ratio atTop
    SquareResidual.constant s ≤ C ∧
    (C=SquareResidual.constant s → q=s^2 ∧ r=2 ∧
      ∀ i : Fin r, (P.F i).g=2 ∧ m=4*(P.F i).S.card ∧ (P.F i).Q.card=2*(P.F i).S.card ∧
        ∃ a : ZMod m, (P.F i).S=(range (P.F i).S.card).image (fun j => a+((4*j : ℕ):ZMod m)) ∧
          (P.F i).Q=(P.F i).S∪shift (P.F i).S 1) := by
  classical
  dsimp only
  let C := limsup (P.asOrdered seed).ratio atTop
  let S := fun i : ℕ => (P.F (P.phase i)).S
  let Q := fun i : ℕ => (P.F (P.phase i)).Q
  let g := fun i : ℕ => (P.F (P.phase i)).g
  let I := range r
  let peak := cyclePeak r q P.phaseMass P.phaseScale
  obtain ⟨H,_,HP⟩ := P.physical_peak_price seed
  have hA (i : ℕ) (hi : i∈I) : P.phaseMass i < C :=
    (H i (Finset.mem_range.mp hi)).1.trans_le (H i (Finset.mem_range.mp hi)).2
  have hI : I.Nonempty := Finset.nonempty_range_iff.mpr P.hr.ne'
  obtain ⟨D,⟨hD,hDE⟩,_⟩ := heterogeneous_unique_phase I P.phaseMass hI
    (fun i _ => P.phase_mass_positive i) q P.hq
  have hDC : D≤ C :=
    heterogeneous_peak_optimal I P.phaseMass peak hI (fun i _ => P.phase_mass_positive i)
      D C hD (fun i hi => (H i (Finset.mem_range.mp hi)).1)
      (fun i hi => (H i (Finset.mem_range.mp hi)).2) (HP.trans hDE.symm)
  have hU : I.biUnion Q = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := hu x
    exact Finset.mem_biUnion.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,by
      have Hj : P.phase i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simpa only [Q,Hj] using hi⟩
  obtain ⟨hSD,hEq⟩ := periodic_price_optimum I m S Q g s q D hI hs hz P.hq
    (fun i _ => (P.F (P.phase i)).nonempty)
    (fun i _ => (P.F (P.phase i)).gap_pos)
    (fun i _ => (P.F (P.phase i)).window) hU hD hDE
  refine ⟨hSD.trans hDC,fun h => ?_⟩
  change C=SquareResidual.constant s at h
  have hD' : D=SquareResidual.constant s := le_antisymm (hDC.trans_eq h) hSD
  obtain ⟨hQ,hR,HR⟩ := hEq hD'
  refine ⟨hQ,by simpa [I] using hR,fun i => ?_⟩
  have HH := HR i.val (Finset.mem_range.mpr i.isLt)
  have Hj : P.phase i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [S,Q,g,Hj] using HH

end PeriodicCycle
end ErdosT3
