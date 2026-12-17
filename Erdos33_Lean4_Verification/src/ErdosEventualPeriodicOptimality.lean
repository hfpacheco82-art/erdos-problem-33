import ErdosLargerPeriodicBlocks
import ErdosIsolatedAsymptotic

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

namespace PeriodicCycle

theorem eventual_admissible_width_lower_cost {m r : ℕ} {q : ℝ} [NeZero m]
    (P : PeriodicCycle m r q) (W : ℕ → ℕ) (seed : Finset ℕ)
    (hW : ∀ᶠ n : ℕ in atTop, let f := P.F (P.phase n)
      let L := P.lo n
      let D := familyBase q (P.θ (P.phase n)) (n/r+1)-L
      isolatedPeriodicCover m f.S f.Q L D (W n))
    (hfinite : ∃ U : ℝ, ∀ᶠ X in atTop, subsetRatio (P.largerOffsets W seed) X≤U) :
    limsup (P.asOrdered seed).ratio atTop ≤
      limsup (subsetRatio (P.largerOffsets W seed)) atTop := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp hW
  let F := (range N).biUnion P.blk
  let u := subsetRatio (P.largerOffsets W seed)
  let e := fun X : ℕ => (F.card:ℝ)/Real.sqrt X
  have H (X : ℕ) : (P.asOrdered seed).ratio X≤ u X+e X := by
    have Hsub : (P.asOrdered seed).trunc X ⊆ subsetCountSet (P.largerOffsets W seed) X ∪ F := by
      intro a ha
      obtain ⟨hx,hA⟩ := Finset.mem_filter.mp ha
      rcases hA with hs|⟨n,hn⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,Or.inl hs⟩)
      · by_cases h : n<N
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr h,hn⟩)
        · apply Finset.mem_union_left
          apply Finset.mem_filter.mpr
          refine ⟨hx,Or.inr ⟨n,?_⟩⟩
          let f := P.F (P.phase n)
          let L := P.lo n
          let D := familyBase q (P.θ (P.phase n)) (n/r+1)-L
          let Y := periodicMinWidth m f.S f.Q f.g L D f.gap_pos f.gap_le f.window
          have HE : Y ≤ W n := Nat.find_min' _ (hN n (by omega))
          have hA' : a∈periodicBlock m f.S L Y := hn
          obtain ⟨hl,hu,hr⟩ := (mem_periodicBlock ..).mp hA'
          exact (mem_periodicBlock ..).mpr ⟨hl,by omega,hr⟩
    have HC := (card_le_card Hsub).trans (card_union_le _ _)
    change ((P.asOrdered seed).trunc X).card / Real.sqrt X ≤ _
    dsimp [u,e,subsetRatio]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast HC) (Real.sqrt_nonneg _)
  have he : Tendsto e atTop (𝓝 0) := by
    have T := sqrt_tends_infty.comp tendsto_natCast_atTop_atTop
    simpa [e,div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp T).const_mul (F.card:ℝ)
  have Le : IsBoundedUnder (· ≥ ·) atTop e := by
    refine ⟨0,?_⟩
    change ∀ᶠ X in atTop, 0≤e X
    exact Filter.Eventually.of_forall (fun _ => by dsimp [e]; positivity)
  have Ue : IsBoundedUnder (· ≤ ·) atTop e :=
    ⟨1,((tendsto_order.mp he).2 1 zero_lt_one).mono (fun _ h => h.le)⟩
  have Lu : IsBoundedUnder (· ≥ ·) atTop u := by
    refine ⟨0,?_⟩
    change ∀ᶠ X in atTop, 0≤u X
    exact Filter.Eventually.of_forall (fun _ => by dsimp [u,subsetRatio]; positivity)
  have Uu : IsBoundedUnder (· ≤ ·) atTop u := hfinite
  have Lp : IsBoundedUnder (· ≥ ·) atTop (P.asOrdered seed).ratio := by
    refine ⟨0,?_⟩
    change ∀ᶠ X in atTop, 0≤(P.asOrdered seed).ratio X
    exact Filter.Eventually.of_forall (fun _ => by unfold OrderedBlocks.ratio OrderedBlocks.value; positivity)
  have Uh : IsBoundedUnder (· ≤ ·) atTop (u+e) := by
    obtain ⟨a,ha⟩ := Uu
    obtain ⟨b,hb⟩ := Ue
    refine ⟨a+b,?_⟩
    change ∀ᶠ X in atTop, u X+e X≤a+b
    change (∀ᶠ X in atTop, u X≤a) at ha
    change (∀ᶠ X in atTop, e X≤b) at hb
    filter_upwards [ha,hb] with X ha' hb'
    exact add_le_add ha' hb' 
  have H₁ := limsup_le_limsup (Filter.Eventually.of_forall H) Lp.isCoboundedUnder_le Uh
  have H₂ := limsup_add_le Lu Uu Le.isCoboundedUnder_le Ue
  rw [he.limsup_eq,add_zero] at H₂
  exact H₁.trans H₂

theorem eventual_periodic_class_cost {m r : ℕ} {q : ℝ} [NeZero m]
    (P : PeriodicCycle m r q) (W : ℕ → ℕ) (seed : Finset ℕ)
    (s : ℝ) (hs : 1<s) (hz : optPoly s=0)
    (hu : ∀ a : ZMod m, ∃ i : Fin r, a∈(P.F i).Q)
    (hW : ∀ᶠ n : ℕ in atTop, let f := P.F (P.phase n)
      let L := P.lo n
      let D := familyBase q (P.θ (P.phase n)) (n/r+1)-L
      isolatedPeriodicCover m f.S f.Q L D (W n))
    (hfinite : ∃ U : ℝ, ∀ᶠ X in atTop, subsetRatio (P.largerOffsets W seed) X≤U) :
    SquareResidual.constant s ≤ limsup (subsetRatio (P.largerOffsets W seed)) atTop := by
  exact ((P.physical_periodic_class_cost seed s hs hz hu).1).trans
    (P.eventual_admissible_width_lower_cost W seed hW hfinite)

end PeriodicCycle
end ErdosT3
