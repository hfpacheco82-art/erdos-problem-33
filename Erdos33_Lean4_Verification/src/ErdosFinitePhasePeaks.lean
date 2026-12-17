import ErdosOrderedCore

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

namespace OrderedBlocks

variable (b : OrderedBlocks)

theorem cycle_subsequence_infty (r p : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => r*n+p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  exact (eventually_ge_atTop n).mono (fun k hk =>
    have H := Nat.mul_le_mul_right k (show 1≤ r by omega)
    by omega)

theorem finite_phase_upper (r : ℕ) (hr : 0 < r) (f : ℕ → ℝ) (P : Fin r → ℝ) (C : ℝ)
    (hC : ∀ i, P i≤ C)
    (H : ∀ i : Fin r, Tendsto (fun j : ℕ => f (r*j+i.val)) atTop (𝓝 (P i))) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, f n≤ C+ε := by
  intro ε he
  have E (i : Fin r) : ∀ᶠ j : ℕ in atTop, f (r*j+i.val)≤ C+ε :=
    ((tendsto_order.mp (H i)).2 _ (by linarith [hC i])).mono (fun _ h => h.le)
  obtain ⟨K,HK⟩ := eventually_atTop.mp (Filter.eventually_all.mpr E)
  filter_upwards [eventually_ge_atTop (r*K)] with n hn
  let i : Fin r := ⟨n%r,Nat.mod_lt _ hr⟩
  let j := n/r
  have hj : K≤ j := by dsimp [j]; exact (Nat.le_div_iff_mul_le hr).2 (by simpa [Nat.mul_comm] using hn)
  have he : r*j+i.val=n := Nat.div_add_mod n r
  exact he ▸ HK j hj i

theorem finite_phase_limsup (r : ℕ) (hr : 0 < r) (P : Fin r → ℝ) (C : ℝ)
    (hC : ∀ i, P i≤ C) (hmax : ∃ i, P i=C)
    (HL : ∀ i : Fin r, Tendsto (fun j : ℕ => b.ledger (r*j+i.val)/Real.sqrt (b.lo (r*j+i.val)))
      atTop (𝓝 (P i)))
    (HU : ∀ i : Fin r, Tendsto (fun j : ℕ => b.ledger (r*j+i.val)/Real.sqrt (b.hi (r*j+i.val)))
      atTop (𝓝 (P i))) :
    limsup b.ratio atTop=C := by
  let f := fun j : ℕ => ((b.seed.card:ℝ)+b.ledger j)/Real.sqrt (b.lo j)
  have HF (i : Fin r) : Tendsto (fun j : ℕ => f (r*j+i.val)) atTop (𝓝 (P i)) := by
    have H := (fraction_const_vanish b.lo b.lo_infty b.seed.card).comp
      (cycle_subsequence_infty r i.val hr)
    have H' := H.add (HL i)
    simp only [zero_add] at H'
    exact H'.congr (fun _ => (add_div ..).symm)
  have Hf := finite_phase_upper r hr f P C hC HF
  have upper (e : ℝ) (he : 0 < e) : ∀ᶠ X in atTop, b.ratio X ≤ C+e := by
    obtain ⟨K,HK⟩ := eventually_atTop.mp ((b.sep.and (Hf e he)).and (tendsto_atTop.mp b.lo_infty 1))
    filter_upwards [eventually_ge_atTop (b.lo K)] with X hX
    obtain ⟨k,hk,hlo,hhi⟩ := b.locate K X hX
    have hpos : 0 < Real.sqrt (b.lo k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < b.lo k by have := (HK k hk).2; omega))
    have Hmono := Real.sqrt_le_sqrt (show (b.lo k:ℝ) ≤ X by exact_mod_cast hlo)
    have Hval := b.value_upper K k X hk (fun n hn => (HK n hn).1.1) hhi
    have Hnon : 0 ≤ (b.seed.card:ℝ)+b.ledger k :=
      add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    have H₁ : b.ratio X ≤ ((b.seed.card:ℝ)+b.ledger k)/Real.sqrt X :=
      div_le_div_of_nonneg_right Hval (Real.sqrt_nonneg (X:ℝ))
    have H₂ : ((b.seed.card:ℝ)+b.ledger k)/Real.sqrt X ≤ f k :=
      div_le_div_of_nonneg_left Hnon hpos Hmono
    exact H₁.trans (H₂.trans (HK k hk).1.2)
  obtain ⟨i,hi⟩ := hmax
  obtain ⟨K,HK⟩ := eventually_atTop.mp b.sep
  have Hhi : Tendsto b.hi atTop atTop := tendsto_atTop_mono b.lo_le_hi b.lo_infty
  have LB (v : ℝ) (hv : ∀ᶠ n : ℕ in atTop, b.ratio n≤ v) : C≤ v := by
    rw [← hi]
    let a : ℝ := ∑ j ∈ range K, ((b.B j).card:ℝ)
    have hs := cycle_subsequence_infty r i.val hr
    have H₁ := (fraction_const_vanish b.hi Hhi a).comp hs
    have Hlim : Tendsto (fun j : ℕ => (b.ledger (r*j+i.val)-a)/Real.sqrt (b.hi (r*j+i.val)))
        atTop (𝓝 (P i)) := by
      simpa only [Function.comp_apply,sub_zero,← sub_div] using (HU i).sub H₁
    apply le_of_tendsto Hlim
    filter_upwards [(Hhi.comp hs).eventually hv,hs.eventually (eventually_ge_atTop K)] with k h hk
    change b.value (b.hi (r*k+i.val))/Real.sqrt (b.hi (r*k+i.val)) ≤ v at h
    exact (div_le_div_of_nonneg_right (b.value_lower K (r*k+i.val) hk HK) (Real.sqrt_nonneg (b.hi (r*k+i.val):ℝ))).trans h
  rw [limsup_eq]
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro e he
    exact csInf_le ⟨_,fun v hv => LB v hv⟩ (upper e he)
  · exact le_csInf ⟨_,upper 1 zero_lt_one⟩ (fun v hv => LB v hv)

end OrderedBlocks
end ErdosT3
