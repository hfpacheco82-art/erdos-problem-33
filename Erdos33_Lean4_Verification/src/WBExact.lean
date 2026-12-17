import WBOne
namespace ErdosT3.WB
open SquareResidual Filter Finset
open scoped Topology

/-- Sharp threshold for exact coverage, even when all squares must be
    positive. A single retained offset proves the failure direction. -/
def ExactCost (s L : ℝ) (pos : Bool) : Prop :=
  ∀ (D : ℕ → Finset ℕ) (U : ℕ → ℝ), (∀ k, 0 ≤ U k) →
    Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0) →
    (∀ᶠ k in atTop, ∀ c ∈ D k, |(c:ℝ)-4*b s k| ≤ U k) →
    ∀ N : ℕ → ℕ, (∀ᶠ k in atTop, (N k:ℝ) ≤ L*(s^k)^2) →
    (∀ᶠ k in atTop, ∀ n ≥ N k, ∃ c : ℕ, (ExteriorOffset s k c ∨ c ∈ D k) ∧
        ∃ u : ℕ, (pos=true → 0<u) ∧ n=c+u^2) →
    ∀ q < (1:ℝ), ∀ᶠ k in atTop, q < ((D k).card:ℝ)/w s k

theorem block_local (s : ℝ) (k c : ℕ) (h : c ∈ block s k) :
    |(c:ℝ)-4*b s k| ≤ 4*(w s k:ℝ) := by
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have hh := mem_range.mp hi
  unfold lo at he
  have ha : 4*(b s k:ℝ) ≤ c := by exact_mod_cast (show 4*b s k ≤ c by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr ha),sub_le_iff_le_add]
  exact_mod_cast (show c ≤ 4*w s k+4*b s k by omega)

theorem exact_threshold (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1=1) (L : ℝ) (pos : Bool) :
    ExactCost s L pos ↔ L < 4*s^4 := by
  constructor
  · intro H
    by_contra! h
    choose c hc hcov using critical_one s hs h1
    let N := fun k => 4*b s (k+2)
    let U := fun k => 4*(w s k:ℝ)
    let D : ℕ → Finset ℕ := fun k => {c k}
    have hN : ∀ᶠ k in atTop, (N k:ℝ) ≤ L*(s^k)^2 :=
      Eventually.of_forall fun k => (boundary_le _ _).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    have hU : Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0) := by
      have hh := ((original_width_scale s hs).mul (invscale s hs)).const_mul 4
      rw [mul_zero,mul_zero] at hh
      convert hh using 1
      funext k
      unfold U
      have hp : 0<s := by linarith
      field_simp
      exact Or.inl (pow_two _).symm
    have hnear : ∀ᶠ k in atTop, ∀ a ∈ D k, |(a:ℝ)-4*b s k| ≤ U k := by
      refine Eventually.of_forall fun k a ha => ?_
      rw [mem_singleton.mp ha]
      exact block_local _ _ _ (hc k)
    have H' := H D U (by intro k; unfold U; positivity) hU hnear N hN
    have impossible : ∀ᶠ k in atTop, (1/2:ℝ)<((D k).card:ℝ)/w s k := by
      apply H' _ _ (by norm_num)
      refine Eventually.of_forall fun k n hn => ?_
      obtain ⟨a,v,ha,hv,he⟩ := hcov k n hn
      exact ⟨a,ha.imp_right (fun e => mem_singleton.mpr e),v,fun _ => hv,he⟩
    obtain ⟨k,hk⟩ := impossible.exists
    have hw : 2≤w s k := by have := wpos s hs k; unfold w at *; omega
    have hw' : (2:ℝ)≤w s k := by exact_mod_cast hw
    have hd := (lt_div_iff₀ (show (0:ℝ)<w s k by linarith)).mp hk
    simp [D] at hd
    linarith
  · intro hl D U hU hUt hn N hN hc
    apply (sharp_threshold s hs h1 L pos).mpr hl D U hU hUt hn N hN (fun _ => ∅) (by simp)
    filter_upwards [hc] with k hk n hne _
    exact hk n hne

/-- The initial floor condition is necessary for starting at 5. -/
theorem first_floor_iff (s : ℝ) (hs : 4/3 ≤ s) :
    (∀ n ≥ 5, ∃ a v : ℕ, 0<a ∧ 0<v ∧ A s a ∧ n=a+v^2) ↔ b s 1=1 := by
  constructor
  · intro H
    obtain ⟨a,v,ha,hv,hA,he⟩ := H 7 (by decide)
    have hsmall : v≤2 := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (show 3≤v by omega) 2
      norm_num at hh
      omega
    have ha' : a=3 ∨ a=6 := by interval_cases v <;> norm_num at he <;> omega
    rcases hA with h|h|⟨j,hj⟩
    · omega
    · omega
    obtain ⟨i,_,e⟩ := mem_image.mp hj
    unfold lo at e
    have h1 : 1≤j := by by_contra! h; have hz : j=0 := (by omega); rw [hz] at e; omega
    have hlow : b s 1 ≤ b s j := by
      apply Nat.floor_mono
      have HH := pow_le_pow_right₀ (show 1≤s by linarith) h1
      gcongr
    have h := b_ge_one s (by linarith) 1
    omega
  · intro h
    exact (exact_positive_cutoff s hs h 5).mpr le_rfl
end ErdosT3.WB
