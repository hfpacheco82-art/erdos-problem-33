import WBPhases
namespace ErdosT3.PeriodicCycle
open Finset Filter
variable {m r : ℕ} {q : ℝ} (P : PeriodicCycle m r q)
noncomputable def tiedTrunc {ι : Type} (f : ι → Fin r) (S : Finset ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun a => a ∈ S ∨
    ∃ i : ι, ∃ k, a ∈ familyBlock (P.F (f i)) q (P.θ (f i)) k)

variable [NeZero m]
theorem tied_trunc_eq {ι : Type} (f : ι → Fin r) (hf : Function.Surjective f)
    (S : Finset ℕ) (X : ℕ) :
    P.tiedTrunc f S X=(P.asOrdered S).trunc X := by
  classical
  ext a
  unfold tiedTrunc OrderedBlocks.trunc
  rw [mem_filter,mem_filter]
  refine and_congr_right fun _ => or_congr_right ?_
  change (∃ i : ι, ∃ k, a ∈ familyBlock (P.F (f i)) q (P.θ (f i)) k) ↔ ∃ n, a ∈ P.blk n
  constructor
  · rintro ⟨i,k,h⟩
    exact ⟨r*k+(f i).val,by rw [P.blk_phase]; exact h⟩
  · rintro ⟨n,h⟩
    obtain ⟨i,hi⟩ := hf (P.phase n)
    exact ⟨i,n/r,by rw [hi]; exact h⟩

theorem tied_price {ι : Type} (f : ι → Fin r) (hf : Function.Surjective f)
    (S : Finset ℕ) :
    limsup (fun X => ((P.tiedTrunc f S X).card:ℝ)/Real.sqrt X) atTop =
      limsup (P.asOrdered S).ratio atTop := by
  simp_rw [P.tied_trunc_eq f hf]
  rfl

/-- An explicit noninjective indexing of an optimum. -/
theorem duplicated_optimum (s : ℝ) (hs : 1<s) (S : Finset ℕ) :
    ∃ f : Fin 3 → Fin 2, f 0=f 1 ∧ Function.Surjective f ∧
      limsup (fun X => (((fourCycle s hs).tiedTrunc f S X).card:ℝ)/Real.sqrt X) atTop =
        SquareResidual.constant s ∧
      ∃ B : ℕ, ∀ n≥B, ∃ a t : ℕ,
          a∈(fourCycle s hs).tiedTrunc f S n ∧ 0<t ∧ n=a+t^2 := by
  let f : Fin 3 → Fin 2 := fun i => if i=2 then 1 else 0
  have hf : Function.Surjective f := by
    intro i
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  refine ⟨f,rfl,hf,((fourCycle s hs).tied_price f hf S).trans (four_cycle_attainment s hs S),?_⟩
  simp_rw [(fourCycle s hs).tied_trunc_eq f hf]
  exact (fourCycle s hs).ordered_physical_positive_coverage S (four_cycle_cover_residues s hs)

/-- Repeating a positive mass in the product gives a strict error. -/
theorem duplicate_product (q C a : ℝ) (hq : 1<q) (ha : 0<a) (hC : a<C)
    (p : ℝ) (hp : p=1/q) : p*(1-a/C)<1/q := by
  rw [hp]
  exact mul_lt_of_lt_one_right (one_div_pos.mpr (by linarith)) (by linarith [div_pos ha (ha.trans hC)])
end ErdosT3.PeriodicCycle
