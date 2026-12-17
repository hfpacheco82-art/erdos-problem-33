import ErdosWeightedBlocks

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

theorem cycle_range_sum (w : ℕ → ℝ) (r k : ℕ) :
    ∑ i ∈ range (r*k), w i = ∑ n ∈ range k, ∑ i ∈ range r, w (r*n+i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

/-- Every cycle has the same normalized weight except for uniformly
    bounded rounding errors. The last, incomplete cycle is treated in
    the same scale, not silently counted as a complete one. -/
theorem general_cycle_ledger_limit (r p : ℕ) (q E : ℝ) (hq : 1 < q)
    (w : ℕ → ℝ) (b : ℕ → ℝ) (hp : p < r)
    (Hw : ∀ k i : ℕ, i < r → |w (r*k+i)-b i*q^k|≤ E) :
    Tendsto (fun k : ℕ => (∑ i ∈ range (r*k+p+1), w i)/q^k) atTop
      (𝓝 ((∑ i ∈ range r, b i)/(q-1)+(∑ i ∈ range (p+1), b i))) := by
  have hq₀ : 0 < q := by linarith
  let W := fun k => ∑ i ∈ range r, w (r*k+i)
  let B := ∑ i ∈ range r, b i
  let P := ∑ i ∈ range (p+1), b i
  have phase_bound (j k : ℕ) (hj : j≤ r) :
      |(∑ i ∈ range j, w (r*k+i))-(∑ i ∈ range j, b i)*q^k| ≤ (j:ℝ)*E := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have H := sum_le_sum (s:=range j) (fun i hi => Hw k i ((Finset.mem_range.mp hi).trans_le hj))
    simpa [nsmul_eq_mul] using H
  have HW : ∀ k : ℕ, |W k-B*q^k| ≤ (r:ℝ)*E := fun k => phase_bound r k le_rfl
  have HL := geometric_ledger_limit q B ((r:ℝ)*E) hq W HW
  have HP : Tendsto (fun k : ℕ => (∑ n ∈ range k, W n)/q^k) atTop (𝓝 (B/(q-1))) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    convert HL.div_const q using 1
    · ext k; rw [pow_succ,div_div]
    · field_simp [hq₀.ne',show q-1 ≠0 by linarith] <;> ring
  have HI : Tendsto (fun k : ℕ => 1/q^k) atTop (𝓝 0) := by
    simpa [div_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ 1/q) ((div_lt_iff₀ hq₀).2 (by simpa using hq)))
  have HE : Tendsto (fun k : ℕ => (∑ i ∈ range (p+1), w (r*k+i))/q^k) atTop (𝓝 P) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    have H := HI.const_mul (((p:ℝ)+1)*E)
    simp only [mul_zero] at H
    refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) H
    have hQ : 0 < q^k := pow_pos hq₀ k
    have HE : (∑ i ∈ range (p+1), w (r*k+i))/q^k-P =
        ((∑ i ∈ range (p+1), w (r*k+i))-P*q^k)/q^k := by
      field_simp [hQ.ne'] <;> ring
    rw [HE,abs_div,abs_of_pos hQ,← div_eq_mul_one_div]
    apply div_le_div_of_nonneg_right _ hQ.le
    simpa only [Nat.cast_add,Nat.cast_one] using phase_bound (p+1) k (by omega)
  exact (HP.add HE).congr (fun k => by
    change (∑ n ∈ range k, W n)/q^k+
      (∑ i ∈ range (p+1), w (r*k+i))/q^k=_
    rw [← add_div]
    conv_rhs => rw [show r*k+p+1=r*k+(p+1) by omega,sum_range_add,cycle_range_sum])

/-- The normalized peaks of the completed and incomplete cycles obey
    the one-step phase-price relation, including the seam of the cycle. -/
theorem phase_ledger_recurrence (r : ℕ) (q : ℝ) (hq : 1 < q)
    (a t : ℕ → ℝ) (ht : ∀ i < r, 0 < t i) :
    let B := ∑ i ∈ range r, a i*t i
    let P := fun i => (B/(q-1)+∑ j ∈ range (i+1), a j*t j)/t i
    (∀ i, i+1 < r → P (i+1)=a (i+1)+P i*t i/t (i+1)) ∧
    (0 < r → P 0=a 0+P (r-1)*t (r-1)/(q*t 0)) := by
  dsimp only
  constructor
  · intro i hi
    rw [Finset.sum_range_succ]
    have h₀ := (ht i (by omega)).ne'
    have h₁ := (ht (i+1) hi).ne'
    field_simp [h₀,h₁] <;> ring
  · intro hr
    rw [show r-1+1=r by omega,Finset.sum_range_one]
    have h₀ := (ht 0 hr).ne'
    have h₁ := (ht (r-1) (by omega)).ne'
    field_simp [h₀,h₁,show q≠0 by linarith,show q-1≠0 by linarith] <;> ring

end ErdosT3
