import ErdosOrderedCore

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

namespace OrderedBlocks

variable (b : OrderedBlocks)

private theorem phase_eventually (f : ℕ → ℝ) (M a b : ℝ)
    (H₀ : Tendsto (fun j : ℕ => f (2*j+0)) atTop (𝓝 a))
    (H₁ : Tendsto (fun j : ℕ => f (2*j+1)) atTop (𝓝 b))
    (B₀ : a < M) (B₁ : b < M) :
    ∀ᶠ k in atTop, f k ≤ M := by
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp ((tendsto_order.mp H₀).2 M B₀)
  obtain ⟨K₁,hK₁⟩ := eventually_atTop.mp ((tendsto_order.mp H₁).2 M B₁)
  filter_upwards [eventually_ge_atTop (2*(K₀+K₁))] with k hk
  let j := k/2
  have hj₀ : K₀ ≤ j := by dsimp [j]; omega
  have hj₁ : K₁ ≤ j := by dsimp [j]; omega
  have hp : k%2=0 ∨ k%2=1 := by omega
  rcases hp with h|h
  · have H : k=2*j+0 := by dsimp [j]; omega
    exact H.symm ▸ (hK₀ j hj₀).le
  · have H : k=2*j+1 := by dsimp [j]; omega
    exact H.symm ▸ (hK₁ j hj₁).le

theorem upper_from_phase_limits (C₀ C₁ : ℝ)
    (HL : ∀ p : ℕ, p < 2 →
      Tendsto (fun j : ℕ => b.ledger (2*j+p)/Real.sqrt (b.lo (2*j+p))) atTop
        (𝓝 (if p=0 then C₀ else C₁))) :
    ∀ e : ℝ, 0 < e → ∀ᶠ X in atTop, b.ratio X ≤ max C₀ C₁+e := by
  intro e he
  let f := fun j : ℕ => ((b.seed.card:ℝ)+b.ledger j)/Real.sqrt (b.lo j)
  have HF (p : ℕ) (hp : p < 2) : Tendsto (fun j : ℕ => f (2*j+p)) atTop
        (𝓝 (if p=0 then C₀ else C₁)) := by
    have H := (fraction_const_vanish b.lo b.lo_infty b.seed.card).comp (double_infty p)
    have H' := H.add (HL p hp)
    simp only [zero_add] at H'
    exact H'.congr (fun j => (add_div ..).symm)
  have H₀ : Tendsto (fun j : ℕ => f (2*j+0)) atTop (𝓝 C₀) := by
    simpa only [if_pos rfl] using HF 0 (by decide)
  have H₁ : Tendsto (fun j : ℕ => f (2*j+1)) atTop (𝓝 C₁) := by
    simpa only [if_neg (by decide : (1:ℕ) ≠ 0)] using HF 1 (by decide)
  have B₀ : C₀ < max C₀ C₁+e := by linarith [le_max_left C₀ C₁]
  have B₁ : C₁ < max C₀ C₁+e := by linarith [le_max_right C₀ C₁]
  have Hf := phase_eventually f (max C₀ C₁+e) C₀ C₁ H₀ H₁ B₀ B₁
  obtain ⟨K,HK⟩ := eventually_atTop.mp ((b.sep.and Hf).and (tendsto_atTop.mp b.lo_infty 1))
  filter_upwards [eventually_ge_atTop (b.lo K)] with X hX
  obtain ⟨k,hk,hlo,hhi⟩ := b.locate K X hX
  have hpos : 0 < Real.sqrt (b.lo k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < b.lo k by have := (HK k hk).2; omega))
  have Hmono := Real.sqrt_le_sqrt (show (b.lo k:ℝ) ≤ X by exact_mod_cast hlo)
  have HL := b.value_upper K k X hk (fun n hn => (HK n hn).1.1) hhi
  have Hnon : 0 ≤ (b.seed.card:ℝ)+b.ledger k := by
    exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  have H₁ : b.ratio X ≤ ((b.seed.card:ℝ)+b.ledger k)/Real.sqrt X :=
    div_le_div_of_nonneg_right HL (Real.sqrt_nonneg (X:ℝ))
  have H₂ : ((b.seed.card:ℝ)+b.ledger k)/Real.sqrt X ≤ f k :=
    div_le_div_of_nonneg_left Hnon hpos Hmono
  exact H₁.trans (H₂.trans (HK k hk).1.2)

theorem limsup_from_phase_limits (C₀ C₁ : ℝ)
    (HL : ∀ p : ℕ, p < 2 →
      Tendsto (fun j : ℕ => b.ledger (2*j+p)/Real.sqrt (b.lo (2*j+p))) atTop
        (𝓝 (if p=0 then C₀ else C₁)))
    (HU : ∀ p : ℕ, p < 2 →
      Tendsto (fun j : ℕ => b.ledger (2*j+p)/Real.sqrt (b.hi (2*j+p))) atTop
        (𝓝 (if p=0 then C₀ else C₁))) :
    limsup b.ratio atTop = max C₀ C₁ := by
  obtain ⟨K,HK⟩ := eventually_atTop.mp b.sep
  have Hhi : Tendsto b.hi atTop atTop := tendsto_atTop_mono b.lo_le_hi b.lo_infty
  have upper := b.upper_from_phase_limits C₀ C₁ HL
  have lower (v : ℝ) (hv : ∀ᶠ n : ℕ in atTop, b.ratio n ≤ v) (p : ℕ) (hp : p < 2) :
      (if p=0 then C₀ else C₁) ≤ v := by
    let a : ℝ := ∑ i ∈ range K, ((b.B i).card:ℝ)
    have H₁ := (fraction_const_vanish b.hi Hhi a).comp (double_infty p)
    have Hlim : Tendsto (fun j : ℕ => (b.ledger (2*j+p)-a)/Real.sqrt (b.hi (2*j+p)))
        atTop (𝓝 (if p=0 then C₀ else C₁)) := by
      simpa only [Function.comp_apply,sub_zero,← sub_div] using (HU p hp).sub H₁
    apply le_of_tendsto Hlim
    filter_upwards [(Hhi.comp (double_infty p)).eventually hv,
      (double_infty p).eventually (eventually_ge_atTop K)] with k h hk
    change b.value (b.hi (2*k+p))/Real.sqrt (b.hi (2*k+p)) ≤ v at h
    exact (div_le_div_of_nonneg_right (b.value_lower K (2*k+p) hk HK) (Real.sqrt_nonneg (b.hi (2*k+p):ℝ))).trans h
  have lb : ∀ v : ℝ, (∀ᶠ n : ℕ in atTop, b.ratio n ≤ v) → max C₀ C₁ ≤ v := by
    intro v hv
    exact max_le (by simpa using lower v hv 0 (by decide)) (by simpa using lower v hv 1 (by decide))
  rw [limsup_eq]
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro e he
    exact csInf_le ⟨_,fun v hv => lb v hv⟩ (upper e he)
  · exact le_csInf ⟨_,upper 1 zero_lt_one⟩ (fun v hv => lb v hv)

end OrderedBlocks
end ErdosT3
