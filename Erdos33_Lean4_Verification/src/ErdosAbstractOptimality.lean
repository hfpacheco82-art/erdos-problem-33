import ErdosGapLogComparison
import ErdosPhase

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

theorem logLoss_strict_mono (x y : ℝ) (hxy : x<y) (hy : y<1) :
    logLoss x < logLoss y := by
  unfold logLoss
  have H := Real.log_lt_log (show 0 < 1-y by linarith) (show 1-y < 1-x by linarith)
  linarith only [H]

theorem sum_logLoss_of_product {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (C q : ℝ) (hC : 0<C) (hA : ∀ i ∈ I, a i<C)
    (h : ∏ i ∈ I, (1-a i/C)=1/q) :
    ∑ i ∈ I, logLoss (a i/C) = Real.log q := by
  have H := Real.log_prod I (fun i => 1-a i/C) (fun i hi =>
    (sub_pos.mpr ((div_lt_one hC).mpr (hA i hi))).ne')
  rw [h,one_div,Real.log_inv] at H
  unfold logLoss
  rw [Finset.sum_neg_distrib,← H,neg_neg]

/-- F, analytic and algebraic part. The stage E physical
    bridge must still derive the coefficients and the phase equation from
    the isolated-block hypotheses, rather than take them as definitions. -/
theorem abstract_heterogeneous_residual_optimum {ι : Type*} (I : Finset ι)
    (g : ι → ℕ) (y β : ι → ℝ) (r q C : ℝ)
    (hI : I.Nonempty) (hr : 1<r) (hz : optPoly r=0) (hq : 1<q)
    (hy : ∀ i ∈ I, 0<y i) (hβ : ∀ i ∈ I, 0≤β i) (hcov : 1 ≤ ∑ i ∈ I, β i)
    (hg : ∀ i ∈ I, 1≤g i)
    (h1 : ∀ i ∈ I, g i=1 → (β i)^3≤(y i)^4)
    (h2 : ∀ i ∈ I, g i=2 → β i≤y i ∧ β i≤y i/2+(y i)^2)
    (h3 : ∀ i ∈ I, 3≤g i → β i≤3*y i/4)
    (hA : ∀ i ∈ I, 2*y i*Real.sqrt (q^2-1)<C)
    (hEq : ∏ i ∈ I, (1-(2*y i*Real.sqrt (q^2-1))/C)=1/q) :
    SquareResidual.constant r ≤ C ∧
      (C=SquareResidual.constant r → q=r^2 ∧ I.card=2 ∧
        ∀ i ∈ I, g i=2 ∧ y i=1/2 ∧ β i=1/2) := by
  let c := SquareResidual.constant r
  let κ := Real.sqrt (q^2-1)
  let a := fun i => 2*y i*κ
  let α := κ/c
  have hc : 0<c := (optimal_cost_near_rational r hr hz).1
  have hκ : 0<κ := Real.sqrt_pos.mpr (by nlinarith only [hq,sq_nonneg (q-1)])
  have hα : 0<α := div_pos hκ hc
  have hD : κ=c*α := by dsimp [α]; field_simp [hc.ne']
  have ha (i : ι) (hi : i ∈ I) : 0<a i := by
    exact mul_pos (mul_pos (by norm_num) (hy i hi)) hκ
  obtain ⟨i₀,hi₀⟩ := hI
  have hC : 0<C := (ha i₀ hi₀).trans (hA i₀ hi₀)
  have SL := sum_logLoss_of_product I a C q hC hA hEq
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hcount : Real.log q ≤ ∑ i ∈ I, β i*Real.log q := by
    rw [← sum_mul]
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hcov hlog.le)
  have Hratio (i : ι) : 2*α*y i=a i/c := by dsimp [α,a]; ring
  have HI (hcA : ∀ i ∈ I, a i<c) (i : ι) (hi : i ∈ I) :
      β i*Real.log q ≤ logLoss (a i/c) ∧
        (β i*Real.log q=logLoss (a i/c) → g i=2 ∧ y i=1/2 ∧ β i=1/2 ∧ q=r^2) := by
    rw [← Hratio]
    exact individual_residual_price r q α (y i) (β i) (g i) hr hz hq hα hD
      (hy i hi) (hβ i hi)
      (by rw [Hratio]; exact (div_lt_one hc).mpr (hcA i hi))
      (hg i hi) (h1 i hi) (h2 i hi) (h3 i hi)
  constructor
  · apply le_of_not_gt
    intro hlt
    have hcA : ∀ i ∈ I, a i<c := fun i hi => (hA i hi).trans hlt
    have Hsum := sum_le_sum (s:=I) (fun i hi => (HI hcA i hi).1)
    have Hlt := Finset.sum_lt_sum_of_nonempty
      (s:=I) (f:=fun i => logLoss (a i/c)) (g:=fun i => logLoss (a i/C)) ⟨i₀,hi₀⟩ (fun i hi =>
        logLoss_strict_mono _ _ (div_lt_div_of_pos_left (ha i hi) hC hlt)
          ((div_lt_one hC).mpr (hA i hi)))
    rw [SL] at Hlt
    exact (not_lt_of_ge (hcount.trans Hsum)) Hlt
  · intro he
    change C=c at he
    have hcA : ∀ i ∈ I, a i<c := by simpa only [he] using hA
    rw [he] at SL
    have HX : ∀ i ∈ I, g i=2 ∧ y i=1/2 ∧ β i=1/2 ∧ q=r^2 := by
      intro i hi
      apply (HI hcA i hi).2
      apply le_antisymm (HI hcA i hi).1
      apply le_of_not_gt
      intro hbad
      have Hs := Finset.sum_lt_sum (s:=I) (fun j hj => (HI hcA j hj).1) ⟨i,hi,hbad⟩
      rw [SL] at Hs
      exact (not_lt_of_ge hcount) Hs
    have Hsum : ∑ i ∈ I, β i*Real.log q = ∑ _ ∈ I, (1/2:ℝ)*Real.log q := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(HX i hi).2.2.1]
    have Hs : ∑ i ∈ I, β i*Real.log q = Real.log q := le_antisymm
      ((Finset.sum_le_sum (fun i hi => (HI hcA i hi).1)).trans_eq SL) hcount
    have Hreal : (I.card:ℝ)=2 := by
      rw [Hsum,Finset.sum_const,nsmul_eq_mul] at Hs
      apply (mul_left_inj' hlog.ne').mp
      nlinarith only [Hs]
    exact ⟨(HX i₀ hi₀).2.2.2,by exact_mod_cast Hreal,
      fun i hi => ⟨(HX i hi).1,(HX i hi).2.1,(HX i hi).2.2.1⟩⟩

end ErdosT3
