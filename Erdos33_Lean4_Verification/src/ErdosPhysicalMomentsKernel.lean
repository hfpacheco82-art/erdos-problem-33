import ErdosMomentProfile
import ErdosSafeWidth

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

/-- An arithmetic root count per offset. The cutoff is an actual
    constraint, not a convention interpreting negative square roots. -/
noncomputable def truncRoots (X a : ℕ) : ℕ :=
  if a ≤ X then Nat.sqrt (X-a)+1 else 0

theorem trunc_roots_exact (X a : ℕ) :
    (∑ t ∈ range (X+1), if a+t^2≤X then (1:ℕ) else 0) = truncRoots X a := by
  classical
  by_cases h : a≤X
  · have HE : (range (X+1)).filter (fun t => a+t^2≤X) = range (Nat.sqrt (X-a)+1) := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
      constructor
      · intro H
        exact Nat.le_sqrt.mpr (by rw [pow_two] at H; omega)
      · intro HT
        have HS := Nat.le_sqrt.mp HT
        have HA : a+t^2≤X := by rw [← pow_two] at HS; omega
        exact ⟨root_bound a t X HA,HA⟩
    rw [← Finset.sum_filter,HE]
    simp [truncRoots,h]
  · have HE : ∀ t : ℕ, ¬ a+t^2≤X := fun t hT => h (by omega)
    simp [truncRoots,h,HE]

theorem trunc_roots_sqrt_error (X a : ℕ) :
    0 ≤ (truncRoots X a:ℝ)-Real.sqrt ((X:ℝ)-(a:ℝ)) ∧
      (truncRoots X a:ℝ)-Real.sqrt ((X:ℝ)-(a:ℝ)) ≤ if a≤X then 1 else 0 := by
  classical
  by_cases h : a≤X
  · let d := X-a
    have H₀ : (Nat.sqrt d:ℝ) ≤ Real.sqrt d := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast (show (Nat.sqrt d)^2 ≤ d by simpa [pow_two] using Nat.sqrt_le d)
    have H₁ : Real.sqrt d ≤ (Nat.sqrt d:ℝ)+1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      exact_mod_cast (show d ≤ (Nat.sqrt d+1)^2 by
        simpa [pow_two] using (Nat.lt_succ_sqrt d).le)
    rw [truncRoots,if_pos h,if_pos h,← Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith only [H₁],by linarith only [H₀]⟩
  · have hn : (X:ℝ)-(a:ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (Nat.le_of_not_ge h))
    simp [truncRoots,h,Real.sqrt_eq_zero_of_nonpos hn]

theorem physical_first_moment_exact (A : Finset ℕ) (X : ℕ) :
    (∑ n ∈ range (X+1), ∑ a ∈ A, ∑ t ∈ range (X+1),
      if n=a+t^2 then (1:ℕ) else 0) = ∑ a ∈ A, truncRoots X a := by
  rw [first_moment]
  apply Finset.sum_congr rfl
  intro a ha
  exact trunc_roots_exact X a

/-- The soft square-root weight differs from the physical first moment by
    at most the number of retained offsets, uniformly at phase seams. -/
theorem physical_moment_sqrt_error (A : Finset ℕ) (X : ℕ) :
    0 ≤ (∑ a ∈ A, (truncRoots X a:ℝ)) -
      (∑ a ∈ A, Real.sqrt ((X:ℝ)-(a:ℝ))) ∧
    (∑ a ∈ A, (truncRoots X a:ℝ)) -
      (∑ a ∈ A, Real.sqrt ((X:ℝ)-(a:ℝ))) ≤ ((A.filter (· ≤ X)).card:ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg (fun a _ => (trunc_roots_sqrt_error X a).1),?_⟩
  calc
    _ ≤ ∑ a ∈ A, (if a≤X then (1:ℝ) else 0) := sum_le_sum (fun a _ => (trunc_roots_sqrt_error X a).2)
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- The square-root weight is one-half-Hölder, including across zero. -/
theorem sqrt_weight_half_holder (x y : ℝ) :
    |Real.sqrt x-Real.sqrt y| ≤ Real.sqrt |x-y| := by
  have H (a b : ℝ) (h : a ≤ b) : Real.sqrt b-Real.sqrt a ≤ Real.sqrt (b-a) := by
    by_cases h₀ : 0 ≤ a
    · have hh : 0 ≤ b-a := sub_nonneg.mpr h
      have hB := Real.sq_sqrt (h₀.trans h)
      have hA := Real.sq_sqrt h₀
      have hC := Real.sq_sqrt hh
      have hM : 0 ≤ Real.sqrt a * Real.sqrt (b-a) := by positivity
      have HH : (Real.sqrt b)^2 ≤ (Real.sqrt a+Real.sqrt (b-a))^2 := by
        nlinarith only [hB,hA,hC,hM]
      have h := le_of_sq_le_sq HH (by positivity)
      linarith
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h₀),sub_zero]
      exact Real.sqrt_le_sqrt (by linarith)
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt h)),abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using H x y h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact H y x h

end ErdosT3
