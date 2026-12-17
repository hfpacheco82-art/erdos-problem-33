import ErdosPhysicalPhaseAttainment
import ErdosClassClosure

namespace ErdosT3.PeriodicCycle
open Finset Filter
variable {m r : ℕ} {q : ℝ}

/-- Comparison of schedules by adjacent ratios. No assumption on their costs. -/
theorem proportional_of_ratios (P Q : PeriodicCycle m r q)
    (h : ∀ i, i+1<r → P.phaseScale i/P.phaseScale (i+1) =
      Q.phaseScale i/Q.phaseScale (i+1)) :
    ∃ d : ℝ, 0<d ∧ ∀ i<r, P.phaseScale i=d*Q.phaseScale i := by
  let d := P.phaseScale 0 / Q.phaseScale 0
  have hp (i : ℕ) : 0<P.phaseScale i := P.pos _
  have hq (i : ℕ) : 0<Q.phaseScale i := Q.pos _
  refine ⟨d,div_pos (hp _) (hq _),?_⟩
  intro i
  induction i with
  | zero => intro _; exact (div_mul_cancel₀ _ (hq 0).ne').symm
  | succ i ih =>
    intro hi
    have H := (div_eq_div_iff (hp (i+1)).ne' (hq (i+1)).ne').mp (h i hi)
    rw [ih (by omega)] at H
    apply mul_left_cancel₀ (hq i).ne'
    rw [← H]
    ring

variable [NeZero m]
/-- At the level of limsup a common dilation is invisible, even with
    integer origins and with different finite seeds. -/
theorem scale_invariant_cost (P Q : PeriodicCycle m r q)
    (S T : Finset ℕ) (hF : P.F=Q.F)
    (d : ℝ) (hd : 0<d) (h : ∀ i<r, P.phaseScale i=d*Q.phaseScale i) :
    limsup (P.asOrdered S).ratio atTop=limsup (Q.asOrdered T).ratio atTop := by
  have hm : P.phaseMass=Q.phaseMass := by
    funext j
    unfold phaseMass phase
    rw [hF]
  have sub (n : ℕ) (hn : n≤r) :
      ∑ i ∈ range n, P.phaseMass i*P.phaseScale i =
      d*∑ i ∈ range n, Q.phaseMass i*Q.phaseScale i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [hm,h i ((mem_range.mp hi).trans_le hn)]
    ring
  have pe (i : ℕ) (hi : i<r) :
      cyclePeak r q P.phaseMass P.phaseScale i=cyclePeak r q Q.phaseMass Q.phaseScale i := by
    unfold cyclePeak
    rw [sub r le_rfl,sub (i+1) hi,h i hi,mul_div_assoc,← mul_add]
    exact mul_div_mul_left _ _ hd.ne'
  obtain ⟨H,⟨i,hi,ei⟩,_⟩ := P.physical_peak_price S
  obtain ⟨G,⟨j,hj,ej⟩,_⟩ := Q.physical_peak_price T
  exact le_antisymm ((ei.symm.trans (pe i hi)).le.trans (G i hi).2)
    ((ej.symm.trans (pe j hj).symm).le.trans (H j hj).2)

/-- Global physical contract: optimum, realization, coverage and exact
    characterization. Only the r-1 internal ratios need be tested. -/
theorem physical_optimum_iff (P : PeriodicCycle m r q)
    (hu : ∀ x : ZMod m, ∃ i : Fin r, x ∈ (P.F i).Q) :
    ∃ (C : ℝ) (R : PeriodicCycle m r q), R.F=P.F ∧
      (∀ i<r, P.phaseMass i<C) ∧ (∏ i ∈ range r, (1-P.phaseMass i/C))=1/q ∧
      ∀ S : Finset ℕ, limsup (R.asOrdered S).ratio atTop=C ∧
      (∃ B : ℕ, ∀ n≥B, ∃ a v : ℕ, a ∈ (R.asOrdered S).trunc n ∧ 0<v ∧ n=a+v^2) ∧
      ∀ Q : PeriodicCycle m r q, Q.F=P.F →
        C ≤ limsup (Q.asOrdered S).ratio atTop ∧
        (limsup (Q.asOrdered S).ratio atTop=C ↔
          ∀ i, i+1<r → Q.phaseScale i/Q.phaseScale (i+1)=1-P.phaseMass (i+1)/C) ∧
        (limsup (Q.asOrdered S).ratio atTop=C →
         Q.phaseScale (r-1)/(q*Q.phaseScale 0)=1-P.phaseMass 0/C) := by
  obtain ⟨C,hC,hprod,hmin,R,hR,he⟩ := P.physical_optimal_phases ∅
  have mass (Q : PeriodicCycle m r q) (e : Q.F=P.F) : Q.phaseMass=P.phaseMass := by
    funext j
    unfold phaseMass phase
    rw [e]
  have inv (Q : PeriodicCycle m r q) (S : Finset ℕ) :
      limsup (Q.asOrdered S).ratio atTop = limsup (Q.asOrdered ∅).ratio atTop :=
    Q.scale_invariant_cost Q S ∅ rfl 1 one_pos (by simp)
  have ratio (Q : PeriodicCycle m r q) (e : Q.F=P.F) (S : Finset ℕ)
      (el : limsup (Q.asOrdered S).ratio atTop=C) :=
    Q.physical_optimal_ratios S C (by rw [mass Q e]; exact hprod) el
  have rr := ratio R hR ∅ he
  rw [mass R hR] at rr
  refine ⟨C,R,hR,hC,hprod,?_⟩
  intro S
  have cov : ∀ x : ZMod m, ∃ i : Fin r, x∈(R.F i).Q := by rw [hR]; exact hu
  refine ⟨(inv R S).trans he, R.ordered_physical_positive_coverage S cov,?_⟩
  intro Q hQ
  refine ⟨(hmin Q hQ).trans_eq (inv Q S).symm,⟨?_,?_⟩,?_⟩
  · intro eq
    simpa only [mass Q hQ] using (ratio Q hQ S eq).1
  · intro eq
    obtain ⟨d,hd,hscale⟩ := Q.proportional_of_ratios R
      (fun i hi => (eq i hi).trans (rr.1 i hi).symm)
    exact (Q.scale_invariant_cost R S ∅ (hQ.trans hR.symm) d hd hscale).trans he
  · intro eq
    simpa only [mass Q hQ] using (ratio Q hQ S eq).2
end ErdosT3.PeriodicCycle
