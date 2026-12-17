import ErdosModuloFourAttainment

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

theorem equal_price_root_forces_balance {ι : Type*} (I : Finset ι) (a p : ι → ℝ)
    (C q : ℝ) (hC : 0 < C) (ha : ∀ i∈I, 0 < a i) (hp : ∀ i∈I, a i < p i ∧ p i≤ C)
    (hP : ∏ i ∈ I, (1-a i/(p i))=1/q)
    (hE : ∏ i ∈ I, (1-a i/C)=1/q) :
    ∀ i∈I, p i=C := by
  have HC (i : ι) (hi : i∈I) : a i < C := (hp i hi).1.trans_le (hp i hi).2
  have HL := sum_logLoss_of_product I a C q hC HC hE
  have H := Real.log_prod I (fun i => 1-a i/p i) (fun i hi =>
    (sub_pos.mpr ((div_lt_one ((ha i hi).trans (hp i hi).1)).mpr (hp i hi).1)).ne')
  rw [hP,one_div,Real.log_inv] at H
  have HP : ∑ i ∈ I, logLoss (a i/p i) = Real.log q := by
    unfold logLoss
    rw [Finset.sum_neg_distrib,← H,neg_neg]
  have HE (i : ι) (hi : i∈I) : logLoss (a i/C) ≤ logLoss (a i/p i) := by
    by_cases h : p i=C
    · simp [h]
    · have hlt : p i < C := lt_of_le_of_ne (hp i hi).2 h
      exact (logLoss_strict_mono _ _
        (div_lt_div_of_pos_left (ha i hi) ((ha i hi).trans (hp i hi).1) hlt)
        ((div_lt_one ((ha i hi).trans (hp i hi).1)).mpr (hp i hi).1)).le
  intro i hi
  apply le_antisymm (hp i hi).2
  apply le_of_not_gt
  intro hlt
  have HH := logLoss_strict_mono _ _
    (div_lt_div_of_pos_left (ha i hi) ((ha i hi).trans (hp i hi).1) hlt)
    ((div_lt_one ((ha i hi).trans (hp i hi).1)).mpr (hp i hi).1)
  have := Finset.sum_lt_sum (s:=I) HE ⟨i,hi,HH⟩
  rw [HL,HP] at this
  exact (lt_irrefl _) this

namespace PeriodicCycle

theorem equality_balances_physical_phases {m r : ℕ} {q : ℝ} [NeZero m] (P : PeriodicCycle m r q)
    (seed : Finset ℕ) (s : ℝ) (hs : 1 < s) (hz : optPoly s=0)
    (hu : ∀ a : ZMod m, ∃ i : Fin r, a∈(P.F i).Q)
    (he : limsup (P.asOrdered seed).ratio atTop=SquareResidual.constant s) :
    ∀ i : Fin r, i.val=1 →
      P.θ i=s*P.θ ⟨0,P.hr⟩ := by
  let c := SquareResidual.constant s
  let κ := Real.sqrt (q^2-1)
  let a := P.phaseMass
  let t := P.phaseScale
  let peak := cyclePeak r q a t
  have hc : 0 < c := (optimal_cost_near_rational s hs hz).1
  obtain ⟨hq,hr,HF⟩ := (P.physical_periodic_class_cost seed s hs hz hu).2 he
  have hM (j : ℕ) (hj : j < r) : a j=κ := by
    have Hphase : P.phase j=⟨j,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    obtain ⟨hg,hm,_,_⟩ := HF ⟨j,hj⟩
    have HM : (m:ℝ)=4*((P.F ⟨j,hj⟩).S.card:ℝ) := by exact_mod_cast hm
    have hm₀ : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    dsimp [a,κ,phaseMass,slotLoad]
    rw [Hphase,hg]
    push_cast
    field_simp [hm₀.ne']
    rw [HM]
    ring
  have hκ : 0<κ := Real.sqrt_pos.mpr (by nlinarith only [P.hq,sq_nonneg (q-1)])
  have hcv : c = s*κ/(s-1) := by
    dsimp [c,κ,SquareResidual.constant,SquareResidual.coef]
    rw [hq,show (s^2)^2=s^4 by ring]
  have hS : 0 < s := by linarith
  have hP (j : ℕ) (hj : j ∈ range r) : 1-a j/c=1/s := by
    rw [hM j (Finset.mem_range.mp hj),hcv]
    field_simp [hS.ne',hκ.ne',show s-1≠0 by linarith] <;> ring
  have Hprod : ∏ j ∈ range r, (1-a j/c)=1/q := by
    rw [Finset.prod_congr rfl hP,Finset.prod_const,Finset.card_range,hr,hq,div_pow,one_pow]
  obtain ⟨HH,_,HP⟩ := P.physical_peak_price seed
  rw [he] at HH
  have Hbal := equal_price_root_forces_balance (range r) a peak c q hc
    (fun j _ => P.phase_mass_positive j) (fun j hj => HH j (Finset.mem_range.mp hj)) HP Hprod
  have Ht (j : ℕ) (_ : j < r) : 0 < t j := P.pos (P.phase j)
  have h0r : 0 < r := P.hr
  have h1r : 1 < r := by omega
  have Hrec := (phase_ledger_recurrence r q P.hq a t Ht).1 0 h1r
  have H0 : peak 0=c := Hbal 0 (Finset.mem_range.mpr h0r)
  have H1 : peak 1=c := Hbal 1 (Finset.mem_range.mpr h1r)
  change peak 1=a 1+peak 0*t 0/t 1 at Hrec
  rw [H0,H1,hM 1 h1r,hcv] at Hrec
  have ht1 := Ht 1 h1r
  have HE : t 1=s*t 0 := by
    have H := (eq_div_iff ht1.ne').mp
      (show s*κ/(s-1)-κ=(s*κ/(s-1))*t 0/t 1 by linarith only [Hrec])
    field_simp [show s-1≠0 by linarith] at H
    exact (mul_left_cancel₀ hκ.ne' (show κ*t 1=κ*(s*t 0) by nlinarith only [H]))
  intro i hi
  have hPh1 : P.phase 1=i := Fin.ext (by change 1%r=i.val; rw [hi,Nat.mod_eq_of_lt h1r])
  have hPh0 : P.phase 0=⟨0,P.hr⟩ := Fin.ext (by simp [phase])
  simpa only [t,phaseScale,hPh1,hPh0] using HE

end PeriodicCycle
end ErdosT3
