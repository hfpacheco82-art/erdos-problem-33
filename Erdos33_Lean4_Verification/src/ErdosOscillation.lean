import ErdosGapProfile

namespace ErdosT3

open Finset
open scoped BigOperators

/-- Exact summation by parts for an oscillatory sequence with variable
    consecutive ratios. This is the discrete step, not an equidistribution
    hypothesis or conclusion. -/
theorem oscillatory_sum_by_parts (a z : ℕ → ℂ)
    (h : ∀ i, z i = a i*(z i-z (i+1))) (n : ℕ) :
    (∑ i ∈ range (n+1), z i) =
      a 0*z 0-a n*z (n+1) +
        ∑ i ∈ range n, (a (i+1)-a i)*z (i+1) := by
  induction n with
  | zero =>
    simpa [mul_sub] using h 0
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    conv_lhs => arg 2; rw [h (n+1)]
    ring

theorem oscillatory_sum_bound (a z : ℕ → ℂ) (M : ℝ)
    (h : ∀ i, z i = a i*(z i-z (i+1))) (n : ℕ)
    (h0 : ‖a 0‖ ≤ M) (h1 : ‖a n‖ ≤ M) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖∑ i ∈ range (n+1), z i‖ ≤ 2*M + ∑ i ∈ range n, ‖a (i+1)-a i‖ := by
  rw [oscillatory_sum_by_parts a z h n]
  have K (x : ℂ) (i : ℕ) : ‖x*z i‖ ≤ ‖x‖ := by
    calc
      ‖x*z i‖ = ‖x‖*‖z i‖ := norm_mul _ _
      _ ≤ ‖x‖*1 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg x)
      _ = _ := mul_one _
  have Hs :
      ‖∑ i ∈ range n, (a (i+1)-a i)*z (i+1)‖ ≤ ∑ i ∈ range n, ‖a (i+1)-a i‖ :=
    (norm_sum_le (range n) (fun i => (a (i+1)-a i)*z (i+1))).trans (sum_le_sum fun i _ => K _ _)
  have He : ‖a 0*z 0-a n*z (n+1)‖ ≤ 2*M := by
    have H := norm_sub_le (a 0*z 0) (a n*z (n+1))
    have L := (K (a 0) 0).trans h0
    have R := (K (a n) (n+1)).trans h1
    linarith
  exact (norm_add_le _ _).trans (add_le_add He Hs)

theorem oscillatory_ratio_variation (z r : ℕ → ℂ) (δ : ℝ) (hd : 0<δ)
    (hr : ∀ i, z (i+1)=r i*z i) (hgap : ∀ i, δ≤‖1-r i‖)
    (hz : ∀ i, ‖z i‖≤1) (n : ℕ) :
    ‖∑ i ∈ range (n+1), z i‖ ≤ 2*δ⁻¹ + ∑ i ∈ range n, ‖r (i+1)-r i‖/δ^2 := by
  let a := fun i => (1-r i)⁻¹
  have Hn (i : ℕ) : 1-r i≠0 := by
    intro h
    have H := hgap i
    rw [h,norm_zero] at H
    linarith
  have H (i : ℕ) : z i = a i*(z i-z (i+1)) := by
    rw [hr i]
    unfold a
    field_simp [Hn i]
    <;> ring
  have hM (i : ℕ) : ‖a i‖ ≤ δ⁻¹ := by
    change ‖(1-r i)⁻¹‖ ≤ δ⁻¹
    rw [norm_inv, inv_le_inv₀ (hd.trans_le (hgap i)) hd]
    exact hgap i
  apply (oscillatory_sum_bound a z δ⁻¹ H n (hM 0) (hM n) hz).trans
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  have E : a (i+1)-a i = (r (i+1)-r i)/((1-r (i+1))*(1-r i)) := by
    unfold a
    field_simp [Hn (i+1), Hn i]
    <;> ring
  rw [E, norm_div,norm_mul]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hd)
  simpa only [pow_two] using mul_le_mul (hgap (i+1)) (hgap i) hd.le (norm_nonneg _)


noncomputable def phasor (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

theorem phasor_norm (x : ℝ) : ‖phasor x‖=1 := by
  simp [phasor,Complex.norm_exp,Complex.mul_re]

theorem phasor_add (x y : ℝ) : phasor (x+y)=phasor x*phasor y := by
  unfold phasor
  push_cast
  rw [add_mul,Complex.exp_add]

/-- Discrete summation kernel in the real phase coordinates used in the
    joint-distribution argument. The phase is measured in radians. -/
theorem phasor_sum_bound (f : ℕ → ℝ) (δ : ℝ) (hd : 0<δ)
    (hgap : ∀ i, δ≤‖1-phasor (f (i+1)-f i)‖) (n : ℕ) :
    ‖∑ i ∈ range (n+1), phasor (f i)‖ ≤
      2*δ⁻¹ + ∑ i ∈ range n, ‖phasor (f (i+2)-f (i+1))-phasor (f (i+1)-f i)‖/δ^2 := by
  apply oscillatory_ratio_variation (z := fun i => phasor (f i))
    (r := fun i => phasor (f (i+1)-f i)) δ hd _ hgap (fun i => (phasor_norm (f i)).le) n
  intro i
  rw [← phasor_add, sub_add_cancel]

#print axioms phasor_sum_bound
#print axioms oscillatory_sum_by_parts
#print axioms oscillatory_sum_bound
#print axioms oscillatory_ratio_variation
end ErdosT3
