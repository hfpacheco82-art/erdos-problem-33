import ErdosJointPrivate

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def extrasBelow (s : ℝ) (P : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun a => P a ∧ ¬ SquareResidual.A s a)

noncomputable def deletedCentral (s : ℝ) (P : ℕ → Prop) (ε : ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (deletedOwnerIndices s P k).filter (fun i =>
    ε*(SquareResidual.w s k:ℝ) ≤ i ∧ (i:ℝ) ≤ (1-ε)*SquareResidual.w s k)

noncomputable def witnessHorizon (s : ℝ) (k : ℕ) : ℕ := 4*SquareResidual.b s (k+2)+2

theorem witness_horizon_sqrt (s : ℝ) (hs : 4/3 ≤ s) (k : ℕ) :
    Real.sqrt (witnessHorizon s k) ≤ Real.sqrt (4*s^4+2)*s^k := by
  have H := SquareResidual.low_b s (k+2)
  rw [show (s^(k+2))^2 = (s^k)^2*s^4 by rw [pow_add]; ring] at H
  have H₁ : 1 ≤ (s^k)^2 := SquareResidual.pow2_ge_one s (by linarith) k
  have HB : (witnessHorizon s k:ℝ) ≤ (4*s^4+2)*(s^k)^2 := by
    unfold witnessHorizon
    push_cast
    nlinarith only [H,H₁]
  exact (Real.sqrt_le_sqrt HB).trans_eq (by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)])

theorem deleted_central_needs_extras (s : ℝ) (hs : 4/3 ≤ s)
    (P : ℕ → Prop) (N : ℕ) (hcover : ∀ n ≥ N, ∃ d : ℕ, P d ∧ ∃ u : ℕ, n=d+u^2)
    (ε : ℝ) (he : 0 < ε) (he₁ : ε < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ((deletedCentral s P ε k).card:ℝ) ≤ C*(extrasBelow s P (witnessHorizon s k)).card := by
  classical
  have hs₀ : 0<s := by linarith
  have hs₁ : 1<s := by linarith
  obtain ⟨α,β,C,hα,hβ,hc,H⟩ := owner_private_witnesses_uniform s hs ε he he₁
  refine ⟨(Real.sqrt (4*s^4+2)+1)/C,by positivity,?_⟩
  have HT := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hs₁ (by decide : 2 ≠ 0))
  have HE : ∀ᶠ k : ℕ in atTop, (N:ℝ)+1 ≤ (s^k)^2 := by
    simpa only [← pow_mul,Nat.mul_comm] using (tendsto_atTop.mp HT ((N:ℝ)+1))
  filter_upwards [H,HE] with k hk heK
  let I := deletedCentral s P ε k
  let M := witnessHorizon s k
  let D := extrasBelow s P M
  have IK (i : ℕ) (hi : i ∈ I) :
      i < SquareResidual.w s k ∧ ¬ P (ownerOffset s k i) ∧
        ε*(SquareResidual.w s k:ℝ) ≤ i ∧ (i:ℝ) ≤ (1-ε)*SquareResidual.w s k := by
    simpa only [I,deletedCentral,deletedOwnerIndices,mem_filter,Finset.mem_range,and_assoc] using hi
  have HI (i : ℕ) (hi : i ∈ I) := hk i (IK i hi).1 (IK i hi).2.2.1 (IK i hi).2.2.2
  have HN : N ≤ SquareResidual.b s k := by
    have H := SquareResidual.high_b s k
    exact_mod_cast (show (N:ℝ) ≤ SquareResidual.b s k by linarith only [heK,H])
  have HD (i : ℕ) (hi : i ∈ I) (t : ℕ) (ht : t ∈ ownerPrivateRoots s k i α β) :
      ownerWitnessTarget s k i t ≤ M ∧ ∃ d ∈ D, ∃ u : ℕ, ownerWitnessTarget s k i t=d+u^2 := by
    obtain ⟨hlo,hhi⟩ := (HI i hi).2 t ht
    have hhi' : ownerWitnessTarget s k i t ≤ M := hhi.le
    obtain ⟨d,hd,u,hu⟩ := hcover _ (by omega : N ≤ ownerWitnessTarget s k i t)
    have hA : ¬ SquareResidual.A s d := by
      intro ha
      unfold ownerPrivateRoots at ht
      have Hd := ((Finset.mem_filter.mp ht).2 d ha u hu).1
      exact (IK i hi).2.1 (Hd ▸ hd)
    exact ⟨hhi',d,mem_filter.mpr ⟨mem_range.mpr (by omega),hd,hA⟩,u,hu⟩
  have HB := joint_private_finite_capacity s k M I D α β (fun i hi => (IK i hi).1) HD
  have HS : (I.card:ℝ)*(C*s^k) ≤ ∑ i ∈ I, ((ownerPrivateRoots s k i α β).card:ℝ) := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s:=I) (fun i hi => (HI i hi).1))
  have HBC : (∑ i ∈ I, ((ownerPrivateRoots s k i α β).card:ℝ)) ≤
      (D.card:ℝ)*((Nat.sqrt M:ℝ)+1) := by exact_mod_cast HB
  have HM : (Nat.sqrt M:ℝ) ≤ Real.sqrt M := by
    have H := Nat.sqrt_le M
    have H' : (Nat.sqrt M:ℝ)^2 ≤ M := by
      exact_mod_cast (show (Nat.sqrt M)^2 ≤ M by simpa [pow_two] using H)
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr H'
  have HM' : (Nat.sqrt M:ℝ)+1 ≤ (Real.sqrt (4*s^4+2)+1)*s^k := by
    have H₁ : 1 ≤ s^k := one_le_pow₀ hs₁.le
    have H₂ := witness_horizon_sqrt s hs k
    change Real.sqrt M ≤ Real.sqrt (4*s^4+2)*s^k at H₂
    nlinarith only [HM,H₁,H₂]
  change (I.card:ℝ) ≤ _*(D.card:ℝ)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).2
  apply (mul_le_mul_right (pow_pos hs₀ k)).mp
  calc
    _ = (I.card:ℝ)*(C*s^k) := by ring
    _ ≤ _ := HS.trans HBC
    _ ≤ (D.card:ℝ)*((Real.sqrt (4*s^4+2)+1)*s^k) :=
      mul_le_mul_of_nonneg_left HM' (by positivity)
    _ = _ := by ring

end ErdosT3
