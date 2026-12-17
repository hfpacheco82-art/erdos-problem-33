import ErdosFinitePhasePeaks
import ErdosCycleProduct

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

/-- Bridge from weights and endpoints of the actual finite integer sets to
    the asymptotic phase-price law. The block sets are counted without
    multiplicity, since `OrderedBlocks` requires eventual separation. -/
theorem ordered_cycle_peak_bridge (b : OrderedBlocks) (r : ℕ) (hr : 0 < r)
    (q E : ℝ) (hq : 1 < q) (a t : ℕ → ℝ)
    (ha : ∀ i < r, 0 < a i) (ht : ∀ i < r, 0 < t i)
    (Hw : ∀ k i : ℕ, i < r → |((b.B (r*k+i)).card:ℝ)-(a i*t i)*q^k|≤ E)
    (HL : ∀ i : Fin r, Tendsto (fun j : ℕ => Real.sqrt (b.lo (r*j+i.val))/q^j) atTop (𝓝 (t i)))
    (HU : ∀ i : Fin r, Tendsto (fun j : ℕ => Real.sqrt (b.hi (r*j+i.val))/q^j) atTop (𝓝 (t i))) :
    let P := cyclePeak r q a t
    ∃ C : ℝ, (∀ i < r, P i≤ C) ∧ (∃ i < r, P i=C) ∧
      limsup b.ratio atTop=C ∧ (∏ i ∈ range r, (1-a i/(P i)))=1/q := by
  dsimp only
  let P := cyclePeak r q a t
  classical
  obtain ⟨i,hi,Hmax⟩ := Finset.exists_max_image (range r) P (Finset.nonempty_range_iff.mpr hr.ne')
  let C := P i
  have HC (j : Fin r) : P j.val≤ C := Hmax j.val (Finset.mem_range.mpr j.isLt)
  have he (v : ℕ → ℕ)
      (Hv : ∀ i : Fin r, Tendsto (fun j : ℕ => Real.sqrt (v (r*j+i.val))/q^j)
        atTop (𝓝 (t i))) (p : Fin r) :
      Tendsto (fun j : ℕ => b.ledger (r*j+p.val)/Real.sqrt (v (r*j+p.val))) atTop (𝓝 (P p.val)) := by
    have H := general_cycle_ledger_limit r p.val q E hq (fun j => ((b.B j).card:ℝ))
      (fun i => a i*t i) p.isLt Hw
    have HP := H.div (Hv p) (ht p.val p.isLt).ne'
    have hq₀ : 0 < q := by linarith
    refine HP.congr (fun k => ?_)
    change (b.ledger (r*k+p.val)/q^k)/(Real.sqrt (v (r*k+p.val))/q^k) = _
    exact div_div_div_cancel_right₀ (pow_ne_zero _ hq₀.ne') _ _
  exact ⟨C,fun j hj => Hmax j (Finset.mem_range.mpr hj),
    ⟨i,Finset.mem_range.mp hi,rfl⟩,
    b.finite_phase_limsup r hr (fun j => P j.val) C HC ⟨⟨i,Finset.mem_range.mp hi⟩,rfl⟩
      (he b.lo HL) (he b.hi HU),
    cycle_phase_product_physical r hr q hq a t ha ht⟩

end ErdosT3
