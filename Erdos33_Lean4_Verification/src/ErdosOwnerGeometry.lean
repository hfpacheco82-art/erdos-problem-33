import ErdosOwnerDeepTail
import ErdosOwnerIsolation
import ErdosReplacement

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def ownerOffset (s : ℝ) (k i : ℕ) : ℕ :=
  SquareResidual.lo s k+4*i

noncomputable def ownerWitnessTarget (s : ℝ) (k i t : ℕ) : ℕ :=
  ownerOffset s k i+(2*t)^2

noncomputable def ownerSeedHits (s : ℝ) (k i : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (naturalSamples (s^k) a b).filter (fun t =>
    ∃ c ∈ ({1,2}:Finset ℕ), ∃ u : ℕ, ownerWitnessTarget s k i t=c+u^2)

theorem owner_target_as_original (s : ℝ) (k i t : ℕ) :
    ownerWitnessTarget s k i t = originalTarget s k (i+t^2) := by
  unfold ownerWitnessTarget ownerOffset originalTarget SquareResidual.lo
  ring

theorem owner_width_le_linear (s : ℝ) (hs : 4/3 ≤ s) (k : ℕ) :
    (SquareResidual.w s k:ℝ) ≤ (2*SquareResidual.coef s+4)*s^k := by
  have H := (abs_le.mp (SquareResidual.width_error s hs k)).2
  have hR : (1:ℝ) ≤ s^k := one_le_pow₀ (by linarith)
  linarith only [H,hR,show (2*SquareResidual.coef s+4)*s^k=2*SquareResidual.coef s*s^k+4*s^k by ring]

/-- Seed collisions are sparse by the divisor bound. This avoids
    a second equidistribution argument for the two exceptional points. -/
theorem owner_seed_hits_uniform (s : ℝ) (hs : 4/3 ≤ s) (a b : ℝ) :
    ∃ e : ℕ → ℝ, (∀ k, 0 ≤ e k) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ k i : ℕ, i < SquareResidual.w s k → ((ownerSeedHits s k i a b).card:ℝ)/s^k ≤ e k := by
  classical
  have hs' : 1 < s := by linarith
  have hs₀ : 0 < s := by linarith
  let W := 2*SquareResidual.coef s+4
  let B := 6+4*W
  have hW : 0 ≤ W := by dsimp [W]; linarith [SquareResidual.coef_pos s hs]
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨C,hC,HC⟩ := finite_replacement_height (1/4) (by norm_num)
  let e := fun k : ℕ => 2*C*B^((1:ℝ)/4)*(((Real.sqrt s)^k)⁻¹)
  have Hs : 1 < Real.sqrt s := by
    have H := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) hs'
    simpa using H
  refine ⟨e,fun k => by dsimp [e]; positivity,?_,?_⟩
  · have H := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt Hs)).const_mul
      (2*C*B^((1:ℝ)/4))
    simpa only [e,mul_zero] using H
  · intro k i hi
    let R := s^k
    let A := ownerOffset s k i
    let S := ownerSeedHits s k i a b
    let T := S.image (ownerWitnessTarget s k i)
    have hR : 0 < R := pow_pos hs₀ _
    have hR₁ : 1 ≤ R := one_le_pow₀ hs'.le
    have hA₀ : 4 ≤ A := by
      have HB := SquareResidual.b_ge_one s hs'.le k
      dsimp [A,ownerOffset,SquareResidual.lo]
      omega
    have hA : (A:ℝ) ≤ B*R^2 := by
      have Hw := owner_width_le_linear s hs k
      have Hi : (i:ℝ) ≤ SquareResidual.w s k := by exact_mod_cast hi.le
      have Hb := SquareResidual.low_b s k
      have Hm : ((k%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show k%2≤1 by omega)
      have HS : R ≤ R^2 := by nlinarith only [mul_nonneg hR.le (sub_nonneg.mpr hR₁)]
      have HT : 1 ≤ R^2 := one_le_pow₀ hR₁
      have HE := mul_le_mul_of_nonneg_left HS hW
      dsimp [A,ownerOffset,SquareResidual.lo]
      push_cast
      change (SquareResidual.b s k:ℝ)≤R^2 at Hb
      change (SquareResidual.w s k:ℝ)≤W*R at Hw
      dsimp only [B]
      nlinarith only [Hb,Hm,Hi,Hw,HT,HE]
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
    have H₀ : ∀ n ∈ T, ∃ u : ℕ, n=A+u^2 := by
      intro n hn
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
      exact ⟨2*t,rfl⟩
    have H₁ : ∀ c ∈ ({1,2}:Finset ℕ), c≤A ∧ c≠A := by
      intro c hc
      have H : c=1 ∨ c=2 := by simpa using hc
      omega
    have H₂ : ∀ n ∈ T, ∃ c ∈ ({1,2}:Finset ℕ), ∃ u : ℕ, n=c+u^2 := by
      intro n hn
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
      have H : t ∈ naturalSamples R a b ∧ ∃ c ∈ ({1,2}:Finset ℕ), ∃ u : ℕ,
          ownerWitnessTarget s k i t=c+u^2 := by simpa only [S,ownerSeedHits,mem_filter] using ht
      exact H.2
    have HB := HC A A T ({1,2}:Finset ℕ) le_rfl H₀ H₁ H₂
    change (S.card:ℝ)/R ≤ e k
    rw [Finset.card_image_of_injective S hIT] at HB
    norm_num at HB
    apply (div_le_div_of_nonneg_right HB hR.le).trans
    have HH := Real.rpow_le_rpow (Nat.cast_nonneg A) hA (by norm_num : 0≤(1:ℝ)/4)
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HH (by positivity)) hR.le).trans_eq
    rw [Real.mul_rpow hB.le (sq_nonneg _),← Real.rpow_natCast,← Real.rpow_mul hR.le]
    have HE : (↑(2:ℕ):ℝ)*(1/4)=1/2 := by norm_num
    rw [HE,← Real.sqrt_eq_rpow]
    have Hr₀ : ∀ j : ℕ, Real.sqrt (s^j) = (Real.sqrt s)^j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hs₀.le _),ih,pow_succ]
    have Hr : Real.sqrt R = (Real.sqrt s)^k := Hr₀ k
    have HR : (Real.sqrt R)^2 = R := Real.sq_sqrt hR.le
    have Hinv : Real.sqrt R / R = (((Real.sqrt s)^k)⁻¹) := by
      rw [← Hr,← HR]
      field_simp [Real.sqrt_pos.mpr hR |>.ne']
    change 2*C*(B^((1:ℝ)/4)*Real.sqrt R)/R=e k
    rw [show 2*C*(B^((1:ℝ)/4)*Real.sqrt R)/R=
      2*C*B^((1:ℝ)/4)*(Real.sqrt R/R) by ring,Hinv]

theorem owner_target_only_own_offset (s : ℝ) (k i t c u : ℕ)
    (hi : i < SquareResidual.w s k) (ht : 0 < t)
    (hL : i < 2*t+1) (hR : SquareResidual.w s k-1-i < 2*t-1)
    (hc : c ∈ SquareResidual.block s k) (he : ownerWitnessTarget s k i t=c+u^2) :
    c=ownerOffset s k i ∧ u=2*t := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
  change ownerOffset s k j=ownerOffset s k i ∧ u=2*t
  have H : u^2=4*(i+t^2-j) := by
    dsimp [ownerWitnessTarget,ownerOffset] at he
    rw [show (2*t)^2=4*t^2 by ring] at he
    omega
  have Hu : u%2=0 := by rcases square_mod_four_even u with h|h <;> omega
  let v := u/2
  have HE : u=2*v := by dsimp [v]; omega
  have HH : i+t^2=j+v^2 := by
    dsimp [ownerWitnessTarget,ownerOffset] at he
    have HE' : u^2=4*v^2 := by rw [HE]; ring
    rw [HE',show (2*t)^2=4*t^2 by ring] at he
    omega
  obtain ⟨h₁,h₂⟩ := owner_unique_in_block hi (mem_range.mp hj) ht hL hR HH
  rw [← h₁,HE,← h₂]
  exact ⟨rfl,rfl⟩

end ErdosT3
