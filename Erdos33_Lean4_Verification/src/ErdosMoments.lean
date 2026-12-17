import SquarePositive

namespace ErdosT3
open Finset
open scoped BigOperators

-- E02: exact double count, with both representation coordinates explicitly bounded.
-- For natural a,t, a+t^2 ≤ X implies t ≤ X, so the root range loses no representations.
theorem root_bound (a t X : ℕ) (h : a+t^2 ≤ X) : t ≤ X := by
  have ht : t ≤ t^2 := by
    cases t with
    | zero => simp
    | succ k => nlinarith [Nat.zero_le k]
  omega

theorem first_moment (A : Finset ℕ) (X : ℕ) :
    (∑ n ∈ range (X+1), ∑ a ∈ A, ∑ t ∈ range (X+1),
      if n=a+t^2 then (1:ℕ) else 0) =
    ∑ a ∈ A, ∑ t ∈ range (X+1), if a+t^2≤X then 1 else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  simp [Finset.mem_range, Nat.lt_succ_iff]

-- E02: phase balancing of two geometric families, without numeric search.
theorem phase_optimal (q t : ℝ) (hq : 1<q) (ht : 0<t) :
    q+Real.sqrt q ≤ max (q+t) (q+q/t) := by
  have hs : 0<Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have he : (Real.sqrt q)^2=q := Real.sq_sqrt (by linarith)
  by_cases H : Real.sqrt q ≤ t
  · exact (add_le_add_left H q).trans (le_max_left _ _)
  · have H' : t ≤ Real.sqrt q := by linarith
    have H'' : Real.sqrt q * t ≤ q := by
      calc
        _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_left H' (le_of_lt hs)
        _ = q := by nlinarith only [he]
    exact (add_le_add_left ((le_div_iff₀ ht).2 H'') q).trans (le_max_right _ _)

theorem phase_attained (q : ℝ) (hq : 1<q) :
    max (q+Real.sqrt q) (q+q/Real.sqrt q) = q+Real.sqrt q := by
  have hs : 0<Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have he : (Real.sqrt q)^2=q := Real.sq_sqrt (by linarith)
  have E : q/Real.sqrt q = Real.sqrt q := by
    apply (div_eq_iff (ne_of_gt hs)).2
    nlinarith only [he]
  rw [E,max_self]

-- E03.7: product identity for the phase ratios.
theorem telescope_ratio (x : ℕ → ℝ) (hx : ∀ i, x i ≠ 0) (n : ℕ) :
    (∏ i ∈ range n, x i / x (i+1)) = x 0 / x n := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [Finset.prod_range_succ,ih]
    field_simp [hx] <;> ring

theorem phase_product (a p x : ℕ → ℝ) (hx : ∀ i, x i ≠ 0)
    (hp : ∀ i, p i ≠ 0) (n : ℕ)
    (hrec : ∀ i, i<n → 1-a i/p i = x i/x (i+1)) :
    (∏ i ∈ range n, (1-a i/p i)) = x 0/x n := by
  calc
    _ = ∏ i ∈ range n, x i/x (i+1) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hrec i (Finset.mem_range.mp hi)
    _ = _ := telescope_ratio x hx n

-- E02 and E07: counting lower bound, valid for arbitrary finite sets and hit relation.
theorem finite_capacity {α β : Type*} (W : Finset α) (D : Finset β)
    (hit : β → α → Prop) [∀ c n, Decidable (hit c n)] (K : ℕ)
    (hCov : ∀ n ∈ W, ∃ c ∈ D, hit c n)
    (hCap : ∀ c ∈ D, (W.filter (hit c)).card ≤ K) : W.card ≤ D.card*K := by
  classical
  calc
    W.card = ∑ n ∈ W, (1:ℕ) := by simp
    _ ≤ ∑ n ∈ W, ∑ c ∈ D, if hit c n then (1:ℕ) else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨c,hc,hh⟩ := hCov n hn
      calc
        (1:ℕ) = (if hit c n then 1 else 0) := by simp [hh]
        _ ≤ ∑ b ∈ D, if hit b n then 1 else 0 :=
          Finset.single_le_sum (f := fun b => if hit b n then (1:ℕ) else 0)
            (fun b hb => Nat.zero_le _) hc
    _ = ∑ c ∈ D, ∑ n ∈ W, if hit c n then (1:ℕ) else 0 := Finset.sum_comm
    _ = ∑ c ∈ D, (W.filter (hit c)).card := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    _ ≤ ∑ c ∈ D, K := Finset.sum_le_sum hCap
    _ = D.card*K := by simp

#print axioms root_bound
#print axioms first_moment
#print axioms phase_optimal
#print axioms phase_attained
#print axioms phase_product
#print axioms finite_capacity
end ErdosT3
