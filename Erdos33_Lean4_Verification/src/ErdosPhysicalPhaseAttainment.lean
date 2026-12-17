import ErdosPhysicalOptimality
import ErdosPhysicalBalance

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

/-- Prefix inverse prices telescope into the actual ledger of a cycle.
    Starting before the first phase at scale 1, the last scale is q. -/
theorem balanced_prefix_ledger (r : ℕ) (hr : 0<r) (q C : ℝ) (hq : 1<q)
    (a : ℕ → ℝ) (ha : ∀ i<r, 0<a i) (hC : ∀ i<r, a i<C)
    (hprod : ∏ i ∈ range r,(1-a i/C)=1/q) :
    let T := fun n => ∏ i ∈ range n, (1-a i/C)⁻¹
    (∀ n≤r, 0<T n) ∧ (∀ n<r, T n<T (n+1)) ∧ T r=q ∧
    (∀ i<r, cyclePeak r q a (fun i => T (i+1)) i=C) := by
  let T := fun n => ∏ i ∈ range n, (1-a i/C)⁻¹
  change (∀ n≤r, 0<T n) ∧ (∀ n<r, T n<T (n+1)) ∧ T r=q ∧
    (∀ i<r, cyclePeak r q a (fun i => T (i+1)) i=C)
  have hc : 0<C := (ha 0 hr).trans (hC 0 hr)
  have hf (i : ℕ) (hi : i<r) : 0<1-a i/C ∧ 1-a i/C<1 :=
    ⟨sub_pos.mpr ((div_lt_one hc).2 (hC i hi)),by linarith [div_pos (ha i hi) hc]⟩
  have ht (n : ℕ) (hn : n≤r) : 0<T n := Finset.prod_pos
    (fun i hi => inv_pos.mpr (hf i ((Finset.mem_range.mp hi).trans_le hn)).1)
  have htS (i : ℕ) : T (i+1)=T i*(1-a i/C)⁻¹ := by unfold T; rw [prod_range_succ]
  have htR : T r=q := by
    unfold T
    rw [Finset.prod_inv_distrib,hprod,one_div,inv_inv]
  refine ⟨ht,fun n hn => ?_,htR,?_⟩
  · rw [htS]
    exact (lt_mul_iff_one_lt_right (ht n hn.le)).2 ((one_lt_inv₀ (hf n hn).1).2 (hf n hn).2)
  have hiEq (i : ℕ) (hi : i<r) : a i*T (i+1)=C*(T (i+1)-T i) := by
    have H : T (i+1)*(1-a i/C)=T i := by
      rw [htS,mul_assoc,inv_mul_cancel₀ (hf i hi).1.ne',mul_one]
    have K := congrArg (fun x : ℝ => C*x) H
    field_simp [hc.ne'] at K
    nlinarith only [K]
  have H (n : ℕ) (hn : n≤r) :
      ∑ i ∈ range n, a i*T (i+1)=C*(T n-1) := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      rw [sum_range_succ,ih (by omega),hiEq n (by omega)]
      ring
  intro i hi
  unfold cyclePeak
  rw [H r le_rfl,H (i+1) (by omega),htR]
  have ht' : 0<T (i+1) := ht (i+1) (by omega)
  field_simp [ht'.ne',show q-1≠0 by linarith] <;> ring

namespace PeriodicCycle

theorem physical_optimal_phases {m r : ℕ} {q : ℝ} [NeZero m]
    (P : PeriodicCycle m r q) (seed : Finset ℕ) :
    ∃ C : ℝ,
      (∀ i<r, P.phaseMass i<C) ∧ (∏ i ∈ range r, (1-P.phaseMass i/C))=1/q ∧
      (∀ Q : PeriodicCycle m r q, Q.F=P.F → C≤limsup (Q.asOrdered seed).ratio atTop) ∧
      ∃ Q : PeriodicCycle m r q, Q.F=P.F ∧ limsup (Q.asOrdered seed).ratio atTop=C := by
  let a := P.phaseMass
  have ha (i : ℕ) (_ : i<r) : 0<a i := P.phase_mass_positive i
  have hI : (range r).Nonempty := Finset.nonempty_range_iff.mpr P.hr.ne'
  obtain ⟨C,⟨hc,hp⟩,_⟩ := heterogeneous_unique_phase (range r) a hI
    (fun i hi => ha i (Finset.mem_range.mp hi)) q P.hq
  have hc' (i : ℕ) (hi : i<r) := hc i (Finset.mem_range.mpr hi)
  let T := fun n => ∏ i ∈ range n, (1-a i/C)⁻¹
  obtain ⟨ht,hs,hr,hpeaks⟩ := balanced_prefix_ledger r P.hr q C P.hq a ha hc' hp
  change (∀ n≤r, 0<T n) at ht
  change (∀ n<r, T n<T (n+1)) at hs
  change T r=q at hr
  change (∀ i<r, cyclePeak r q a (fun i => T (i+1)) i=C) at hpeaks
  let B : PeriodicCycle m r q := {
    hr := P.hr
    hq := P.hq
    F := P.F
    θ := fun i => T (i.val+1)
    pos := fun i => ht _ (by omega)
    ordered := fun i j h => by rw [← h]; exact hs _ (by omega)
    seam := by
      rw [show r-1+1=r by have := P.hr; omega,hr]
      have h := hs 0 P.hr
      have ht₀ : T 0=1 := by simp [T]
      rw [ht₀] at h
      nlinarith only [mul_lt_mul_of_pos_left h (show 0<q by linarith [P.hq])]
  }
  have mEq (Q : PeriodicCycle m r q) (hQ : Q.F=P.F) : Q.phaseMass=a := by
    funext j
    unfold phaseMass a phase
    rw [hQ]
    rfl
  refine ⟨C,hc',hp,?_,B,rfl,?_⟩
  · intro Q hQ
    obtain ⟨H,_,HP⟩ := Q.physical_peak_price seed
    rw [mEq Q hQ] at H HP
    exact heterogeneous_peak_optimal (range r) a (cyclePeak r q a Q.phaseScale) hI
      (fun i hi => ha i (Finset.mem_range.mp hi)) C _ hc
      (fun i hi => (H i (Finset.mem_range.mp hi)).1)
      (fun i hi => (H i (Finset.mem_range.mp hi)).2) (HP.trans hp.symm)
  · obtain ⟨_,⟨i,hi,he⟩,_⟩ := B.physical_peak_price seed
    rw [mEq B rfl] at he
    rw [← he]
    have hsc (j : ℕ) (hj : j<r) : B.phaseScale j=T (j+1) := by
      change T (j%r+1)=T (j+1)
      rw [Nat.mod_eq_of_lt hj]
    unfold cyclePeak at *
    have H₁ : ∑ j ∈ range r, a j*B.phaseScale j = ∑ j ∈ range r, a j*T (j+1) :=
      sum_congr rfl (fun j hj => by rw [hsc j (Finset.mem_range.mp hj)])
    have H₂ : ∑ j ∈ range (i+1), a j*B.phaseScale j = ∑ j ∈ range (i+1), a j*T (j+1) :=
      sum_congr rfl (fun j hj => by rw [hsc j (by have := Finset.mem_range.mp hj; omega)])
    simp only [H₁,H₂,hsc i hi]
    exact hpeaks i hi

/-- Equality in the physical max problem fixes every consecutive phase
    ratio, including the seam. The common initial scale is free. -/
theorem physical_optimal_ratios {m r : ℕ} {q : ℝ} [NeZero m]
    (P : PeriodicCycle m r q) (seed : Finset ℕ) (C : ℝ)
    (hprod : ∏ i ∈ range r,(1-P.phaseMass i/C)=1/q)
    (he : limsup (P.asOrdered seed).ratio atTop=C) :
    (∀ i, i+1<r →
      P.phaseScale i/P.phaseScale (i+1)=1-P.phaseMass (i+1)/C) ∧
    P.phaseScale (r-1)/(q*P.phaseScale 0)=1-P.phaseMass 0/C := by
  let a := P.phaseMass
  let t := P.phaseScale
  let p := cyclePeak r q a t
  obtain ⟨H,_,HP⟩ := P.physical_peak_price seed
  rw [he] at H
  have hc : 0<C := (P.phase_mass_positive 0).trans ((H 0 P.hr).1.trans_le (H 0 P.hr).2)
  have heq (i : ℕ) (hi : i<r) : p i=C :=
    equal_price_root_forces_balance (range r) a p C q hc
      (fun i _ => P.phase_mass_positive i) (fun i hi => H i (Finset.mem_range.mp hi))
      HP hprod i (Finset.mem_range.mpr hi)
  have ht (i : ℕ) : 0<t i := P.pos (P.phase i)
  have Rec := phase_ledger_recurrence r q P.hq a t (fun i _ => ht i)
  have hRec (i : ℕ) (hi : i+1<r) : p (i+1)=a (i+1)+p i*t i/t (i+1) := Rec.1 i hi
  have hSeam : p 0=a 0+p (r-1)*t (r-1)/(q*t 0) := Rec.2 P.hr
  refine ⟨fun i hi => ?_,?_⟩
  · have K := hRec i hi
    rw [heq (i+1) hi,heq i (by omega)] at K
    have H' : C*(t i/t (i+1))=C-a (i+1) := by
      rw [← mul_div_assoc]
      linarith only [K]
    change t i/t (i+1)=1-a (i+1)/C
    calc
      _ = (C-a (i+1))/C := (eq_div_iff hc.ne').2 (by rw [mul_comm]; exact H')
      _ = _ := by rw [sub_div,div_self hc.ne']
  · rw [heq 0 P.hr,heq (r-1) (by have := P.hr; omega)] at hSeam
    change t (r-1)/(q*t 0)=1-a 0/C
    have hc' : C*(t (r-1)/(q*t 0))=C-a 0 := by
      rw [← mul_div_assoc]
      linarith only [hSeam]
    calc
      _ = (C-a 0)/C := (eq_div_iff hc.ne').2 (by rw [mul_comm]; exact hc')
      _ = _ := by rw [sub_div,div_self hc.ne']

end PeriodicCycle
end ErdosT3
