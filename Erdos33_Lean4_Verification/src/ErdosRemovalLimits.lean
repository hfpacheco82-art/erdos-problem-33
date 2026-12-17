import ErdosRemovalDensity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def subsetCountSet (A' : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter A'

noncomputable def subsetRatio (A' : ℕ → Prop) (X : ℕ) : ℝ :=
  (subsetCountSet A' X).card / Real.sqrt X

theorem deletion_count_identity (s : ℝ) (A' : ℕ → Prop)
    (hsub : ∀ a, A' a → SquareResidual.A s a) (X : ℕ) :
    (deletedBelow s A' X).card+(subsetCountSet A' X).card=(SquareResidual.countSet s X).card := by
  classical
  have H : subsetCountSet A' X ⊆ SquareResidual.countSet s X := by
    intro a ha
    simp only [subsetCountSet,Finset.mem_filter] at ha
    exact Finset.mem_filter.mpr ⟨ha.1,hsub a ha.2⟩
  have HE : SquareResidual.countSet s X \ subsetCountSet A' X = deletedBelow s A' X := by
    ext a
    simp only [Finset.mem_sdiff,SquareResidual.countSet,subsetCountSet,deletedBelow,Finset.mem_filter]
    tauto
  rw [← HE]
  exact card_sdiff_add_card_eq_card H

theorem ratio_deletion_identity (s : ℝ) (A' : ℕ → Prop)
    (hsub : ∀ a, A' a → SquareResidual.A s a) (X : ℕ) :
    SquareResidual.ratio s X =
      subsetRatio A' X + ((deletedBelow s A' X).card:ℝ)/Real.sqrt X := by
  have H : ((deletedBelow s A' X).card:ℝ)+(subsetCountSet A' X).card =
      SquareResidual.count s X := by
    unfold SquareResidual.count
    exact_mod_cast deletion_count_identity s A' hsub X
  unfold SquareResidual.ratio subsetRatio
  rw [← add_div,add_comm,H]

theorem normalized_limits_preserved (s : ℝ) (hs : 4/3 ≤ s)
    (A' : ℕ → Prop) (hsub : ∀ a, A' a → SquareResidual.A s a)
    (N : ℕ) (hcover : ∀ n ≥ N, ∃ a : ℕ, A' a ∧ ∃ t : ℕ, n=a+t^2)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) (r : ℝ) :
    Tendsto (fun j => SquareResidual.ratio s (u j)) atTop (𝓝 r) ↔
      Tendsto (fun j => subsetRatio A' (u j)) atTop (𝓝 r) := by
  have H := (deletion_density_zero s hs A' hsub N hcover).comp hu
  constructor
  · intro h
    simpa only [sub_zero] using (h.sub H).congr (fun j => by
      rw [ratio_deletion_identity s A' hsub]
      simp)
  · intro h
    simpa only [add_zero] using (h.add H).congr (fun j => (ratio_deletion_identity s A' hsub (u j)).symm)

theorem normalized_extrema_preserved (s : ℝ) (hs : 4/3 ≤ s)
    (A' : ℕ → Prop) (hsub : ∀ a, A' a → SquareResidual.A s a)
    (N : ℕ) (hcover : ∀ n ≥ N, ∃ a : ℕ, A' a ∧ ∃ t : ℕ, n=a+t^2) :
    limsup (SquareResidual.ratio s) atTop = limsup (subsetRatio A') atTop ∧
    liminf (SquareResidual.ratio s) atTop = liminf (subsetRatio A') atTop := by
  let d := fun X : ℕ => ((deletedBelow s A' X).card:ℝ)/Real.sqrt X
  let u := subsetRatio A'
  have H : Tendsto d atTop (𝓝 0) := deletion_density_zero s hs A' hsub N hcover
  have H₀ : IsBoundedUnder (· ≥ ·) atTop d := by
    refine ⟨0, ?_⟩
    change ∀ᶠ X in atTop, 0 ≤ d X
    exact Filter.Eventually.of_forall (fun X => by dsimp [d]; positivity)
  have HU : IsBoundedUnder (· ≤ ·) atTop d := ⟨1, (tendsto_order.mp H).2 1 zero_lt_one |>.mono (fun _ h => h.le)⟩
  have Hu₀ : IsBoundedUnder (· ≥ ·) atTop u := by
    refine ⟨0, ?_⟩
    change ∀ᶠ X in atTop, 0 ≤ u X
    exact Filter.Eventually.of_forall (fun X => by dsimp [u,subsetRatio]; positivity)
  have HuU : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨SquareResidual.constant s+1, ?_⟩
    change ∀ᶠ X in atTop, u X ≤ SquareResidual.constant s+1
    filter_upwards [SquareResidual.upper_eventually s hs 1 zero_lt_one] with X hx
    rw [ratio_deletion_identity s A' hsub] at hx
    have HD : 0 ≤ d X := by dsimp [d]; positivity
    change u X + d X ≤ _ at hx
    linarith
  have E : SquareResidual.ratio s = u+d := funext (ratio_deletion_identity s A' hsub)
  rw [E]
  have HS₁ := limsup_add_le Hu₀ HuU H₀.isCoboundedUnder_le HU
  have HS₂ := le_limsup_add HuU Hu₀.isCoboundedUnder_le HU H₀
  have HI₁ := le_liminf_add Hu₀ HuU H₀ HU.isCoboundedUnder_ge
  have HI₂ := liminf_add_le H₀ HU Hu₀ HuU.isCoboundedUnder_ge
  rw [add_comm d u] at HI₂
  rw [H.limsup_eq,add_zero] at HS₁
  rw [H.liminf_eq,add_zero] at HS₂ HI₁
  rw [H.limsup_eq,zero_add] at HI₂
  exact ⟨le_antisymm HS₁ HS₂,le_antisymm HI₂ HI₁⟩

noncomputable def ownerHasWitness (s : ℝ) (a : ℕ) : Prop :=
  ∃ n t : ℕ, n = a + t^2 ∧ 0 < t ∧
    ∀ c : ℕ, SquareResidual.A s c → ∀ u : ℕ, n=c+u^2 → a=c

/-- The offsets without a private witness have zero limiting proportion. -/
theorem witnessless_fraction_zero (s : ℝ) (hs : 4/3 ≤ s) :
    Tendsto (fun k : ℕ => ((deletedOwnerIndices s (ownerHasWitness s) k).card:ℝ) /
      SquareResidual.w s k) atTop (𝓝 0) := by
  classical
  have hs' : 1 < s := by linarith
  have HW : Tendsto (fun k : ℕ => (SquareResidual.w s k:ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr (fun x => ?_)
    have H := tendsto_pow_atTop_atTop_of_one_lt hs'
    have hc := SquareResidual.coef_pos s hs
    filter_upwards [(tendsto_atTop.mp H ((x+4)/(2*SquareResidual.coef s)))] with k hk
    have H₂ := (div_le_iff₀ (show 0 < 2*SquareResidual.coef s by positivity)).mp hk
    have he := (abs_le.mp (SquareResidual.width_error s hs k)).1
    linarith only [he,H₂,show s^k*(2*SquareResidual.coef s)=2*SquareResidual.coef s*s^k by ring]
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := min (1/4) (δ/8)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he₁ : ε < 1/2 := (min_le_left ..).trans_lt (by norm_num)
  obtain ⟨α,β,C,hα,hβ,hc,H⟩ := owner_private_witnesses_uniform s hs ε he he₁
  filter_upwards [H,tendsto_atTop.mp HW (8/δ+1)] with k hk hw
  have hw₀ : 0 < (SquareResidual.w s k : ℝ) := lt_of_lt_of_le (by positivity) hw
  have hkeep : ∀ i < SquareResidual.w s k, ε*(SquareResidual.w s k:ℝ) ≤ i →
      (i:ℝ) ≤ (1-ε)*SquareResidual.w s k → ownerHasWitness s (ownerOffset s k i) := by
    intro i hi hlo hhi
    obtain ⟨Hc,_⟩ := hk i hi hlo hhi
    have hp : 0 < ((ownerPrivateRoots s k i α β).card:ℝ) :=
      (mul_pos hc (pow_pos (by linarith : 0 < s) _)).trans_le Hc
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (by exact_mod_cast hp)
    unfold ownerPrivateRoots at ht
    obtain ⟨htm,htw⟩ := Finset.mem_filter.mp ht
    have hp : α*s^k ≤ (t:ℝ) := by
      exact Nat.ceil_le.mp (Finset.mem_Ico.mp htm).1
    have hpos : 0 < (t:ℝ) := (mul_pos hα (pow_pos (by linarith : 0 < s) _)).trans_le hp
    have ht₀ : 0 < t := by exact_mod_cast hpos
    refine ⟨ownerWitnessTarget s k i t,2*t,rfl,by omega,?_⟩
    exact fun c hc u hu => (htw c hc u hu).1.symm
  have HB := deleted_owner_indices_bound s (ownerHasWitness s) k ε he.le hkeep
  have Hε : 2*ε ≤ δ/4 := by
    have := min_le_right (1/4:ℝ) (δ/8)
    linarith only [this]
  have hwδ : 2 < (3*δ/4)*(SquareResidual.w s k:ℝ) := by
    have hew : 8/δ < (SquareResidual.w s k:ℝ) := by linarith
    have HH := (div_lt_iff₀ hδ).mp hew
    nlinarith only [HH]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by positivity) hw₀.le)]
  apply (div_lt_iff₀ hw₀).2
  exact HB.trans_lt (by
    linarith only [hwδ,mul_le_mul_of_nonneg_right Hε hw₀.le,
      show 2*ε*(SquareResidual.w s k:ℝ)= (2*ε)*(SquareResidual.w s k:ℝ) by rfl])

end ErdosT3
