import WBBoundary
namespace ErdosT3.WB
open SquareResidual Filter Finset
open scoped Topology

/-- All legal localized replacements above a moving horizon bounded by L R².
    The square convention is chosen by pos. -/
def UniversalCost (s L : ℝ) (pos : Bool) : Prop :=
  ∀ (D : ℕ → Finset ℕ) (U : ℕ → ℝ), (∀ k, 0 ≤ U k) →
    Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0) →
    (∀ᶠ k in atTop, ∀ c ∈ D k, |(c:ℝ)-4*b s k| ≤ U k) →
    ∀ N : ℕ → ℕ, (∀ᶠ k in atTop, (N k:ℝ) ≤ L*(s^k)^2) →
    ∀ E : ℕ → Finset ℕ, Tendsto (fun k => ((E k).card:ℝ)/(s^k)^2) atTop (𝓝 0) →
    (∀ᶠ k in atTop, ∀ n ≥ N k, n ∉ E k →
      ∃ c : ℕ, (ExteriorOffset s k c ∨ c ∈ D k) ∧
        ∃ u : ℕ, (pos=true → 0<u) ∧ n=c+u^2) →
    ∀ q < (1:ℝ), ∀ᶠ k in atTop, q < ((D k).card:ℝ)/w s k

theorem sharp_threshold (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1=1) (L : ℝ) (pos : Bool) :
    UniversalCost s L pos ↔ L < 4*s^4 := by
  constructor
  · intro H
    by_contra! h
    let N := fun k => 4*b s (k+2)
    let E := fun k => Ico (N k) (N k+8)
    have hN : ∀ᶠ k in atTop, (N k:ℝ) ≤ L*(s^k)^2 :=
      Eventually.of_forall fun k => (boundary_le _ _).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    have hE : Tendsto (fun k => ((E k).card:ℝ)/(s^k)^2) atTop (𝓝 0) := by
      have hh := ((invscale s hs).pow 2).const_mul 8
      simpa [E,Nat.card_Ico,div_pow,← mul_div_assoc] using hh
    have H' := H (fun _ => ∅) (fun _ => 0) (by simp) (by simp) (by simp) N hN E hE
    have H'' : ∀ᶠ k in atTop, (0:ℝ)<((∅:Finset ℕ).card:ℝ)/w s k := by
      apply H' _ 0 zero_lt_one
      refine Eventually.of_forall fun k n hn hn' => ?_
      have hcut : N k+8 ≤ n := le_of_not_gt fun hlt => hn' (mem_Ico.mpr ⟨hn,hlt⟩)
      obtain ⟨c,u,hc,hu,he⟩ := critical_positive s hs h1 k n hcut
      exact ⟨c,Or.inl hc,u,fun _ => hu,he⟩
    obtain ⟨k,hk⟩ := H''.exists
    simp at hk
  · intro hl D U hU hUt hn N hN E hE hc
    apply moving_cut_rigidity s hs D U hU hUt hn N L hl hN E hE
    filter_upwards [hc] with k hk n hne he
    obtain ⟨c,hc',u,_,hu⟩ := hk n hne he
    exact ⟨c,hc',u,hu⟩
end ErdosT3.WB
