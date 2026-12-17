import ErdosPhysicalBalance
import ErdosRemovalLimits

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

namespace PeriodicCycle

variable {m r : ℕ} {q : ℝ} (P : PeriodicCycle m r q)

noncomputable def largerOffsets (W : ℕ → ℕ) (seed : Finset ℕ) (a : ℕ) : Prop :=
  a ∈ seed ∨ ∃ n, a∈periodicBlock m (P.F (P.phase n)).S (P.lo n) (W n)

theorem minimal_contained_in_admissible [NeZero m] (W : ℕ → ℕ) (seed : Finset ℕ)
    (hW : ∀ n : ℕ, let f := P.F (P.phase n)
      let L := P.lo n
      let D := familyBase q (P.θ (P.phase n)) (n/r+1)-L
      isolatedPeriodicCover m f.S f.Q L D (W n)) (X : ℕ) :
    (P.asOrdered seed).trunc X ⊆ subsetCountSet (P.largerOffsets W seed) X := by
  classical
  intro a ha
  obtain ⟨hx,hA⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨hx,?_⟩
  rcases hA with hs|⟨n,hn⟩
  · exact Or.inl hs
  · let f := P.F (P.phase n)
    let L := P.lo n
    let D := familyBase q (P.θ (P.phase n)) (n/r+1)-L
    let H := periodicMinWidth m f.S f.Q f.g L D f.gap_pos f.gap_le f.window
    have HH : H≤ W n := by
      unfold H periodicMinWidth
      exact Nat.find_min' _ (hW n)
    have HN : a∈periodicBlock m f.S L H := hn
    obtain ⟨ha₀,ha₁,haS⟩ := (mem_periodicBlock ..).mp HN
    exact Or.inr ⟨n,(mem_periodicBlock ..).mpr ⟨ha₀,by omega,haS⟩⟩

/-- A block may be longer than its isolated minimum, even long enough
    to overlap. This never improves the limsup. The real-valued limsup
    comparison explicitly requires an eventual finite upper bound. -/
theorem admissible_width_lower_cost [NeZero m] (W : ℕ → ℕ) (seed : Finset ℕ)
    (hW : ∀ n : ℕ, let f := P.F (P.phase n)
      let L := P.lo n
      let D := familyBase q (P.θ (P.phase n)) (n/r+1)-L
      isolatedPeriodicCover m f.S f.Q L D (W n))
    (hfinite : ∃ U : ℝ, ∀ᶠ X in atTop, subsetRatio (P.largerOffsets W seed) X≤ U) :
    limsup (P.asOrdered seed).ratio atTop ≤
      limsup (subsetRatio (P.largerOffsets W seed)) atTop := by
  have H (X : ℕ) : (P.asOrdered seed).ratio X≤ subsetRatio (P.largerOffsets W seed) X := by
    exact div_le_div_of_nonneg_right
      (by unfold OrderedBlocks.value; exact_mod_cast Finset.card_le_card (P.minimal_contained_in_admissible W seed hW X))
      (Real.sqrt_nonneg _)
  have he (v : ℝ) (hv : ∀ᶠ X in atTop, subsetRatio (P.largerOffsets W seed) X≤ v) :
      ∀ᶠ X in atTop, (P.asOrdered seed).ratio X≤ v := hv.mono (fun X h => (H X).trans h)
  have HP : BddBelow {v : ℝ | ∀ᶠ X in atTop, (P.asOrdered seed).ratio X≤ v} := by
    refine ⟨0,fun v hv => ?_⟩
    obtain ⟨X,hX⟩ := (show ∀ᶠ X in atTop, (P.asOrdered seed).ratio X≤ v from hv).exists
    exact (by unfold OrderedBlocks.ratio OrderedBlocks.value; positivity : 0≤(P.asOrdered seed).ratio X).trans hX
  rw [limsup_eq,limsup_eq]
  exact le_csInf hfinite (fun v hv => csInf_le HP (he v hv))

theorem larger_periodic_class_cost [NeZero m] (W : ℕ → ℕ) (seed : Finset ℕ)
    (s : ℝ) (hs : 1 < s) (hz : optPoly s=0)
    (hu : ∀ a : ZMod m, ∃ i : Fin r, a∈(P.F i).Q)
    (hW : ∀ n : ℕ, let f := P.F (P.phase n)
      let L := P.lo n
      let D := familyBase q (P.θ (P.phase n)) (n/r+1)-L
      isolatedPeriodicCover m f.S f.Q L D (W n))
    (hfinite : ∃ U : ℝ, ∀ᶠ X in atTop, subsetRatio (P.largerOffsets W seed) X≤ U) :
    SquareResidual.constant s ≤ limsup (subsetRatio (P.largerOffsets W seed)) atTop := by
  exact ((P.physical_periodic_class_cost seed s hs hz hu).1).trans
    (P.admissible_width_lower_cost W seed hW hfinite)

theorem larger_periodic_class_rigidity [NeZero m] (W : ℕ → ℕ) (seed : Finset ℕ)
    (s : ℝ) (hs : 1 < s) (hz : optPoly s=0)
    (hu : ∀ a : ZMod m, ∃ i : Fin r, a∈(P.F i).Q)
    (hW : ∀ n : ℕ, let f := P.F (P.phase n)
      let L := P.lo n
      let D := familyBase q (P.θ (P.phase n)) (n/r+1)-L
      isolatedPeriodicCover m f.S f.Q L D (W n))
    (hfinite : ∃ U : ℝ, ∀ᶠ X in atTop, subsetRatio (P.largerOffsets W seed) X≤U)
    (he : limsup (subsetRatio (P.largerOffsets W seed)) atTop=SquareResidual.constant s) :
    q=s^2 ∧ r=2 ∧
      (∀ i : Fin r, (P.F i).g=2 ∧ m=4*(P.F i).S.card ∧
        ∃ a : ZMod m, (P.F i).S=(range (P.F i).S.card).image (fun j => a+((4*j : ℕ):ZMod m)) ∧
          (P.F i).Q=(P.F i).S∪shift (P.F i).S 1) ∧
      ∀ i : Fin r, i.val=1 → P.θ i=s*P.θ ⟨0,P.hr⟩ := by
  obtain ⟨hl,heq⟩ := P.physical_periodic_class_cost seed s hs hz hu
  have H := le_antisymm ((P.admissible_width_lower_cost W seed hW hfinite).trans_eq he) hl
  obtain ⟨hq,hr,HF⟩ := heq H
  exact ⟨hq,hr,fun i => ⟨(HF i).1,(HF i).2.1,(HF i).2.2.2⟩,
    P.equality_balances_physical_phases seed s hs hz hu H⟩

end PeriodicCycle
end ErdosT3
