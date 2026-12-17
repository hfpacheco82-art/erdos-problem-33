import ErdosEventualPeriodicOptimality
import ErdosDecimalCertificate

namespace ErdosT3

open Set Filter Finset

namespace PeriodicCycle

theorem ordered_physical_positive_coverage {m r : ℕ} {q : ℝ} [NeZero m]
    (P : PeriodicCycle m r q) (seed : Finset ℕ)
    (hu : ∀ a : ZMod m, ∃ i : Fin r, a∈(P.F i).Q) :
    ∃ B : ℕ, ∀ n≥B, ∃ a t : ℕ,
      a∈(P.asOrdered seed).trunc n ∧ 0<t ∧ n=a+t^2 := by
  classical
  have H : (univ.biUnion (fun i : Fin r => (P.F i).Q))=(univ : Finset (ZMod m)) := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := hu x
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  obtain ⟨B,hB⟩ := periodic_interleaving_eventual_coverage
    (univ : Finset (Fin r)) m (fun i => (P.F i).S) (fun i => (P.F i).Q)
    (fun i => (P.F i).g) q P.hq P.θ (fun i _ => P.pos i)
    (fun i _ => (P.F i).gap_pos) (fun i _ => (P.F i).gap_le)
    (fun i _ => (P.F i).window) H
  refine ⟨B,fun n hn => ?_⟩
  obtain ⟨i,_,k,a,t,ha,ht,he⟩ := hB n hn
  refine ⟨a,t,?_,ht,he⟩
  unfold OrderedBlocks.trunc
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (by omega),Or.inr ⟨r*k+i.val,?_⟩⟩
  change a∈P.blk (r*k+i.val)
  rw [P.blk_phase]
  exact ha

end PeriodicCycle

/-- Exact optimum and a physically covering realization in the residual
    common-ratio class. The theorem does not quantify over arbitrary
    additive complements of the squares. -/
theorem residual_geometric_class_closed :
    ∃ (s c : ℝ) (hs : 1<s), optPoly s=0 ∧ c=SquareResidual.constant s ∧
      (58769226378/10000000000:ℝ)<c ∧ c<58769226379/10000000000 ∧
      c<SquareResidual.referenceCost ∧
      (∀ m r : ℕ, ∀ q : ℝ, ∀ _ : NeZero m, ∀ P : PeriodicCycle m r q,
        (∀ a : ZMod m, ∃ i : Fin r, a∈(P.F i).Q) →
        ∀ seed : Finset ℕ, c≤limsup (P.asOrdered seed).ratio atTop) ∧
      (∀ seed : Finset ℕ, limsup ((fourCycle s hs).asOrdered seed).ratio atTop=c ∧
        ∃ B : ℕ, ∀ n≥B, ∃ a t : ℕ,
          a∈((fourCycle s hs).asOrdered seed).trunc n ∧ 0<t ∧ n=a+t^2) := by
  obtain ⟨s,hl,hr,hz,_,hc⟩ := optimum_below_reference_cost
  have hs : 1<s := by linarith
  obtain ⟨cl,cu⟩ := optimum_cost_decimal s hs hz
  refine ⟨s,SquareResidual.constant s,hs,hz,rfl,cl,cu,hc,?_,?_⟩
  · intro m r q inst P hu seed
    exact (P.physical_periodic_class_cost seed s hs hz hu).1
  · intro seed
    exact ⟨four_cycle_attainment s hs seed,
      (fourCycle s hs).ordered_physical_positive_coverage seed (four_cycle_cover_residues s hs)⟩

end ErdosT3
