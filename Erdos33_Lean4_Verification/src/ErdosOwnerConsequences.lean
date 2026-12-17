import ErdosPrivateWitnesses

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem interior_owners_retained (s : ℝ) (hs : 4/3 ≤ s) (A' : ℕ → Prop)
    (hsub : ∀ a, A' a → SquareResidual.A s a)
    (N : ℕ) (hcover : ∀ n ≥ N, ∃ a : ℕ, A' a ∧ ∃ t : ℕ, n=a+t^2)
    (ε : ℝ) (he : 0 < ε) (he₁ : ε < 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ i < SquareResidual.w s k,
      ε*(SquareResidual.w s k:ℝ) ≤ i → (i:ℝ) ≤ (1-ε)*SquareResidual.w s k →
      A' (ownerOffset s k i) := by
  classical
  have hs' : 1 < s := by linarith
  obtain ⟨α,β,C,hα,hβ,hC,H⟩ := owner_private_witnesses_uniform s hs ε he he₁
  have HT := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hs' (by decide : 2 ≠ 0))
  have HE : ∀ᶠ k : ℕ in atTop, (N:ℝ)+1 ≤ (s^k)^2 := by
    simpa only [← pow_mul,Nat.mul_comm] using (tendsto_atTop.mp HT ((N:ℝ)+1))
  filter_upwards [H,HE] with k hk he i hi hiLo hiHi
  obtain ⟨Hc,H⟩ := hk i hi hiLo hiHi
  have hpos : 0 < ((ownerPrivateRoots s k i α β).card:ℝ) :=
    (mul_pos hC (pow_pos (by linarith : 0 < s) _)).trans_le Hc
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨Ht,_⟩ := H t ht
  have HN : N ≤ SquareResidual.b s k := by
    have H := SquareResidual.high_b s k
    exact_mod_cast (show (N:ℝ) ≤ SquareResidual.b s k by linarith only [he,H])
  obtain ⟨a,ha,u,hu⟩ := hcover _ (by omega : N ≤ ownerWitnessTarget s k i t)
  have Hv : ∀ a, SquareResidual.A s a → ∀ u, ownerWitnessTarget s k i t=a+u^2 →
      a=ownerOffset s k i ∧ u=2*t := by
    unfold ownerPrivateRoots at ht
    exact (Finset.mem_filter.mp ht).2
  rwa [← (Hv a (hsub a ha) u hu).1]

/-- Every deletion of an interior owner forces a polynomial number
    of distinct substitutes, even if the substitute set itself is
    unbounded in height before irrelevant elements are discarded. -/
theorem owner_replacement_power_uniform (s : ℝ) (hs : 4/3 ≤ s) (ε η : ℝ)
    (he : 0 < ε) (he₁ : ε < 1/2) (hη : 0 < η) :
    ∃ α β C : ℝ, 0 < α ∧ α < β ∧ 0 < C ∧
      ∀ᶠ k : ℕ in atTop, ∀ i < SquareResidual.w s k,
        ε*(SquareResidual.w s k:ℝ) ≤ i → (i:ℝ) ≤ (1-ε)*SquareResidual.w s k →
        ∀ D : Finset ℕ, ownerOffset s k i ∉ D →
        (∀ t ∈ ownerPrivateRoots s k i α β, ∃ d ∈ D, ∃ u : ℕ, ownerWitnessTarget s k i t=d+u^2) →
        C*((SquareResidual.b s k:ℝ)^((1/2:ℝ)-η)) ≤ D.card := by
  classical
  have hs' : 1 < s := by linarith
  have hs₀ : 0 < s := by linarith
  obtain ⟨α,β,c₀,hα,hβ,hc₀,HH⟩ := owner_private_witnesses_uniform s hs ε he he₁
  let K := 8*s^4+2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C,hC,HC⟩ := replacement_power_lower η K c₀ hη hK hc₀
  refine ⟨α,β,C,hα,hβ,hC,?_⟩
  filter_upwards [HH] with k hk i hi hiLo hiHi D hDn hc
  obtain ⟨Hc,H⟩ := hk i hi hiLo hiHi
  let T := ownerPrivateRoots s k i α β
  let A := ownerOffset s k i
  let W := T.image (ownerWitnessTarget s k i)
  let M := 4*SquareResidual.b s (k+2)+2
  let D' := D.filter (fun d => d ≤ M)
  have hIT : Function.Injective (ownerWitnessTarget s k i) := by
    intro x y he
    rcases lt_trichotomy x y with h|h|h
    · have H := Nat.pow_lt_pow_left (show 2*x<2*y by omega) (by decide : 2≠0)
      dsimp [ownerWitnessTarget] at he
      omega
    · exact h
    · have H := Nat.pow_lt_pow_left (show 2*y<2*x by omega) (by decide : 2≠0)
      dsimp [ownerWitnessTarget] at he
      omega
  have HW : W.card=T.card := Finset.card_image_of_injective T hIT
  have hb₁ : 1 ≤ SquareResidual.b s k := SquareResidual.b_ge_one s hs'.le k
  have hb : 0 < SquareResidual.b s k := by omega
  have hRM : (M:ℝ) ≤ K*(SquareResidual.b s k:ℝ) := by
    have H₁ := SquareResidual.high_b s k
    have H₂ := SquareResidual.low_b s (k+2)
    have H₃ : (1:ℝ)≤SquareResidual.b s k := by exact_mod_cast hb₁
    rw [show (s^(k+2))^2 = (s^k)^2*s^4 by rw [pow_add]; ring] at H₂
    have H₄ := mul_le_mul_of_nonneg_right (show (s^k)^2≤2*(SquareResidual.b s k:ℝ) by linarith) (pow_nonneg hs₀.le 4)
    dsimp [M,K]
    push_cast
    nlinarith only [H₂,H₃,H₄]
  have hco : 0 < W.card := by
    have H' : 0 < (T.card:ℝ) := (mul_pos hc₀ (pow_pos hs₀ _)).trans_le Hc
    rw [HW]
    exact_mod_cast H'
  have Hw (n : ℕ) (hn : n ∈ W) : n < M := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    exact (H t ht).2
  have HA : A ≤ M := by
    obtain ⟨n,hn⟩ := Finset.card_pos.mp hco
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    have H := (H t ht).2
    unfold A ownerWitnessTarget at *
    omega
  have H₁ : c₀*Real.sqrt (SquareResidual.b s k:ℝ) ≤ W.card := by
    rw [HW]
    have H := Real.sqrt_le_sqrt (SquareResidual.low_b s k)
    rw [Real.sqrt_sq (pow_nonneg hs₀.le _)] at H
    exact (mul_le_mul_of_nonneg_left H hc₀.le).trans Hc
  have H₂ : ∀ n ∈ W, ∃ u : ℕ, n=A+u^2 := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    exact ⟨2*t,rfl⟩
  have H₃ : ∀ d ∈ D', d≤M ∧ d≠A := fun d hd =>
    ⟨(mem_filter.mp hd).2,fun e => hDn (by simpa only [show d = ownerOffset s k i from e] using (Finset.mem_filter.mp hd).1)⟩
  have H₄ : ∀ n ∈ W, ∃ d ∈ D', ∃ u : ℕ, n=d+u^2 := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨d,hd,u,hu⟩ := hc t ht
    exact ⟨d,mem_filter.mpr ⟨hd,by have := (H t ht).2; omega⟩,u,hu⟩
  exact (HC (SquareResidual.b s k) M A W D' hb hRM HA H₁ H₂ H₃ H₄).trans
    (by exact_mod_cast Finset.card_le_card (filter_subset _ _ : D' ⊆ D))

end ErdosT3
