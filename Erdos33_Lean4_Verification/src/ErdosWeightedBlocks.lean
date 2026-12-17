import SquareLimits

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

/-- Bounded rounding errors do not change the normalized geometric ledger. -/
theorem geometric_ledger_limit (q B E : ℝ) (hq : 1 < q) (w : ℕ → ℝ)
    (hw : ∀ j, |w j-B*q^j| ≤ E) :
    Tendsto (fun k : ℕ => (∑ j ∈ range (k+1), w j)/q^k) atTop
      (𝓝 (B*q/(q-1))) := by
  have hq₀ : 0 < q := by linarith
  have hne : q-1 ≠ 0 := by linarith
  have hE : 0 ≤ E := (abs_nonneg _).trans (hw 0)
  have HI : Tendsto (fun k : ℕ => 1/q^k) atTop (𝓝 0) := by
    simpa [div_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ 1/q) ((div_lt_iff₀ hq₀).2 (by simpa using hq)))
  have HL : Tendsto (fun k : ℕ => (k:ℝ)/q^k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hq
  have HE : Tendsto (fun k : ℕ => E*((k:ℝ)/q^k)+(E+|B/(q-1)|)*(1/q^k)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (HL.const_mul E).add (HI.const_mul (E+|B/(q-1)|))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) HE
  have hQ : 0 < q^k := pow_pos hq₀ _
  have HS : ∑ j ∈ range (k+1), B*q^j = B*((q^(k+1)-1)/(q-1)) := by
    rw [← mul_sum,geom_sum_eq (by linarith)]
  have HF : (∑ j ∈ range (k+1), w j)/q^k-B*q/(q-1) =
      ((∑ j ∈ range (k+1), (w j-B*q^j))-B/(q-1))/q^k := by
    rw [Finset.sum_sub_distrib,HS,pow_succ]
    field_simp [hQ.ne',hne] <;> ring
  rw [HF,abs_div,abs_of_pos hQ]
  apply (div_le_iff₀ hQ).2
  have HH : |∑ j ∈ range (k+1), (w j-B*q^j)| ≤ ((k:ℝ)+1)*E := by
    calc
      _ ≤ ∑ j ∈ range (k+1), |w j-B*q^j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _ ∈ range (k+1), E := sum_le_sum (fun j _ => hw j)
      _ = _ := by simp [nsmul_eq_mul]
  have H := (abs_sub _ (B/(q-1))).trans (add_le_add_right HH _)
  convert H using 1
  field_simp [hQ.ne']
  ring

/-- Turning the ledger into a cycle peak: no assumption that one
    phase dominates the other. The odd cumulative count includes
    both j-th blocks; the even one includes the odd blocks only up to j−1. -/
theorem two_family_ledgers (q t κ E : ℝ) (hq : 1 < q)
    (w₀ w₁ : ℕ → ℝ)
    (hw₀ : ∀ j, |w₀ j-(2*κ)*q^j| ≤ E)
    (hw₁ : ∀ j, |w₁ j-(2*κ*t)*q^j| ≤ E) :
    Tendsto (fun k : ℕ =>
        ((∑ j ∈ range (k+1), w₀ j)+(∑ j ∈ range k, w₁ j))/q^k)
      atTop (𝓝 (2*κ*(q+t)/(q-1))) ∧
    Tendsto (fun k : ℕ =>
        ((∑ j ∈ range (k+1), w₀ j)+(∑ j ∈ range (k+1), w₁ j))/q^k)
      atTop (𝓝 (2*κ*q*(1+t)/(q-1))) := by
  have hq₀ : 0 < q := by linarith
  have H₀ := geometric_ledger_limit q (2*κ) E hq w₀ hw₀
  have H₁ := geometric_ledger_limit q (2*κ*t) E hq w₁ hw₁
  have HE : Tendsto (fun k : ℕ => (∑ j ∈ range k, w₁ j)/q^k) atTop (𝓝 (2*κ*t/(q-1))) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    convert H₁.div_const q using 1
    · ext k
      simp only [pow_succ,div_div]
    · field_simp [hq₀.ne',show q-1 ≠ 0 by linarith] <;> ring
  constructor
  · convert H₀.add HE using 1
    · ext k
      simp [add_div]
    · ring
  · convert H₀.add H₁ using 1
    · ext k
      simp [add_div]
    · ring

end ErdosT3
