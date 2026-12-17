import WBOne
namespace ErdosT3.WB
open SquareResidual Finset

/-- At the critical floor an infinite coverage test reduces to one integer. -/
theorem one_test (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1=1) (k : ℕ) (D : Finset ℕ) :
    (∀ n ≥ 4*b s (k+2), ∃ a v : ℕ, (ExteriorOffset s k a ∨ a ∈ D) ∧
        0<v ∧ n=a+v^2) ↔
      ∃ a v : ℕ, (ExteriorOffset s k a ∨ a ∈ D) ∧ 0<v ∧ lo s (k+2)=a+v^2 := by
  constructor
  · intro h
    exact h _ (by unfold lo; omega)
  · intro h n hn
    by_cases e : n=lo s (k+2)
    · rwa [e]
    obtain ⟨a,v,ha,hv,he⟩ := critical_single_hole s hs h1 k n hn e
    exact ⟨a,v, Or.inl ha,hv,he⟩

/-- A sharp finite obstruction to deleting without replacement. -/
theorem twelve_fails :
    ¬ ∃ a v : ℕ, ExteriorOffset (4/3) 0 a ∧ 0<v ∧ 12=a+v^2 := by
  rintro ⟨a,v,ha,hv,he⟩
  have hsmall : v≤3 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show 4≤v by omega) 2
    norm_num at hh
    omega
  have h : a=11 ∨ a=8 ∨ a=3 := by interval_cases v <;> norm_num at he <;> omega
  rcases ha with h'|h'|⟨j,hj,hj'⟩
  · omega
  · omega
  obtain ⟨i,_,e⟩ := mem_image.mp hj'
  unfold lo at e
  have ht : 2≤j := by
    by_contra! h'
    have h'': j=1 := by omega
    rw [h''] at e
    omega
  have hg : 3≤b (4/3) j := by
    apply Nat.le_floor
    have H := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4/3) ht
    norm_num
    nlinarith
  omega
end ErdosT3.WB
