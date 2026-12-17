import ErdosClassClosure
import ErdosOwnerConsequences
import WBDecision
namespace ErdosT3.AuditV03
open Finset Filter SquareResidual

/-- 3.6. A lower bound in the sense of arbitrarily large cuts, including
    unbounded ratios. No finite-limsup assumption. -/
theorem wide_lower {m r : ℕ} {q : ℝ} [NeZero m]
    (P : PeriodicCycle m r q) (W : ℕ → ℕ) (seed : Finset ℕ)
    (s : ℝ) (hs : 1<s) (hz : optPoly s=0)
    (hu : ∀ a : ZMod m, ∃ i : Fin r, a∈(P.F i).Q)
    (hW : ∀ᶠ n : ℕ in atTop, let f := P.F (P.phase n)
      let L := P.lo n
      let D := familyBase q (P.θ (P.phase n)) (n/r+1)-L
      isolatedPeriodicCover m f.S f.Q L D (W n)) :
    ∀ z < constant s, ∀ N : ℕ, ∃ X ≥ N, z < subsetRatio (P.largerOffsets W seed) X := by
  intro z hz' N
  by_contra! h
  have E := eventually_atTop.2 ⟨N,h⟩
  have Hb : IsBoundedUnder (· ≥ ·) atTop (subsetRatio (P.largerOffsets W seed)) := by
    refine ⟨0,?_⟩
    change ∀ᶠ X in atTop, 0 ≤ subsetRatio _ X
    exact Eventually.of_forall fun _ => by unfold subsetRatio; positivity
  exact (not_le_of_gt hz') ((P.eventual_periodic_class_cost W seed s hs hz hu hW ⟨z,E⟩).trans
    (limsup_le_of_le Hb.isCoboundedUnder_le E))

/-- 6.3. Audit the explicit choice of floor square root, beyond mere
    existence of a retained offset. -/
theorem floor_repair (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1=1) (k : ℕ) :
    let d := b s (k+2)-b s k
    let t := d.sqrt
    let c := lo s k+4*(d-t^2)
    c∈block s k ∧ 0<t ∧ lo s (k+2)=c+(2*t)^2 ∧
    ∀ n ≥ 4*b s (k+2), ∃ a v : ℕ, (ExteriorOffset s k a ∨ a=c) ∧ 0<v ∧ n=a+v^2 := by
  let d := b s (k+2)-b s k
  let t := d.sqrt
  let c := lo s k+4*(d-t^2)
  have hw := wpos s hs k
  unfold w at hw
  have hd : 0<d := by
    by_contra! h
    have H : d=0 := by omega
    unfold d at H
    simp [T,H] at hw
  have hlo : t^2≤d := Nat.sqrt_le' d
  have hhi : d<(t+1)^2 := Nat.lt_succ_sqrt' d
  have ht : 0<t := by by_contra! h; have h0 : t=0 := (by omega); rw [h0] at hhi; norm_num at hhi; omega
  have hT : d≤(T s k)^2 := Tsq s k
  have hi : d-t^2<2*T s k := by
    by_cases h : T s k ≤ t
    · have h' := Nat.pow_le_pow_left h 2
      omega
    · rw [show (t+1)^2=t^2+2*t+1 by ring] at hhi
      omega
  have he : lo s (k+2)=c+(2*t)^2 := by
    dsimp [c,lo]
    rw [mul_pow]
    norm_num
    unfold d at hlo hd ⊢
    omega
  refine ⟨mem_image.mpr ⟨d-t^2,mem_range.mpr hi,rfl⟩,ht,he,?_⟩
  have hh := (WB.one_test s hs h1 k {c}).mpr ⟨c,2*t,Or.inr (mem_singleton_self _),by omega,he⟩
  simpa only [mem_singleton] using hh

/-- 6.1. Fix the same physical set of targets before quantifying eta. -/
noncomputable def targets (s α β : ℝ) (k i : ℕ) :=
  (ownerPrivateRoots s k i α β).image (ownerWitnessTarget s k i)

theorem private_contract (s : ℝ) (hs : 4/3 ≤ s) (ε : ℝ)
    (he : 0 < ε) (he₁ : ε < 1/2) :
    ∃ α β c₀ : ℝ, 0 < α ∧ α < β ∧ 0 < c₀ ∧
      (∀ᶠ k : ℕ in atTop, ∀ i < w s k,
        ε*(w s k:ℝ) ≤ i → (i:ℝ) ≤ (1-ε)*w s k →
        c₀*s^k ≤ (targets s α β k i).card ∧
        ∀ n ∈ targets s α β k i, 4*b s k ≤ n ∧ n < 4*b s (k+2)+2 ∧
          ∃ v : ℕ, A s (ownerOffset s k i) ∧ n=ownerOffset s k i+v^2 ∧
            ∀ a : ℕ, A s a → ∀ u : ℕ, n=a+u^2 → a=ownerOffset s k i ∧ u=v) ∧
      ∀ η : ℝ, 0<η → ∃ C : ℝ, 0<C ∧
      ∀ᶠ k : ℕ in atTop, ∀ i < w s k,
        ε*(w s k:ℝ) ≤ i → (i:ℝ) ≤ (1-ε)*w s k →
        ∀ D : Finset ℕ, ownerOffset s k i ∉ D →
        (∀ n ∈ targets s α β k i, ∃ d ∈ D, ∃ u : ℕ, n=d+u^2) →
        C*((b s k:ℝ)^((1/2:ℝ)-η)) ≤ D.card := by
  classical
  have hs' : 1 < s := by linarith
  have hs₀ : 0 < s := by linarith
  obtain ⟨α,β,c₀,hα,hβ,hc₀,HH⟩ := owner_private_witnesses_uniform s hs ε he he₁
  refine ⟨α,β,c₀,hα,hβ,hc₀,?_,?_⟩
  · filter_upwards [HH] with k hk i hi hlo hhi
    obtain ⟨hcard,hb⟩ := hk i hi hlo hhi
    constructor
    · have hinj : Function.Injective (ownerWitnessTarget s k i) := by
        intro x y h
        unfold ownerWitnessTarget at h
        nlinarith
      rw [targets,card_image_of_injective _ hinj]
      exact hcard
    · intro n hn
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
      exact ⟨(hb t ht).1,(hb t ht).2,2*t,
        Or.inr (Or.inr ⟨k,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩⟩),rfl,(mem_filter.mp ht).2⟩
  intro η hη
  -- The following height truncation is adapted from CP14 ErdosOwnerConsequences.
  let K := 8*s^4+2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C,hC,HC⟩ := replacement_power_lower η K c₀ hη hK hc₀
  refine ⟨C,hC,?_⟩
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
    obtain ⟨d,hd,u,hu⟩ := hc _ (mem_image.mpr ⟨t,ht,rfl⟩)
    exact ⟨d,mem_filter.mpr ⟨hd,by have := (H t ht).2; omega⟩,u,hu⟩
  exact (HC (SquareResidual.b s k) M A W D' hb hRM HA H₁ H₂ H₃ H₄).trans
    (by exact_mod_cast Finset.card_le_card (filter_subset _ _ : D' ⊆ D))

#print axioms wide_lower
#print axioms floor_repair
#print axioms private_contract
#check @wide_lower
#check @floor_repair
#check @private_contract
end ErdosT3.AuditV03
