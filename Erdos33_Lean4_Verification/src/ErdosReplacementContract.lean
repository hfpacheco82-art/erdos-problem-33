import ErdosExteriorRigidity

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

/-- A common eventual-coverage cutoff implies the physical interior-window
    contract. The cutoff is independent of which block is replaced. -/
theorem localized_rigidity_under_common_cutoff (s : ℝ) (hs : 4/3 ≤ s)
    (D : ℕ → Finset ℕ) (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k)
    (hUt : Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0))
    (hnear : ∀ᶠ k : ℕ in atTop, ∀ c ∈ D k, |(c:ℝ)-4*SquareResidual.b s k| ≤ U k)
    (N₀ : ℕ)
    (hcoverage : ∀ᶠ k : ℕ in atTop, ∀ n ≥ N₀,
      ∃ c : ℕ, (ExteriorOffset s k c ∨ c ∈ D k) ∧ ∃ u : ℕ, n=c+u^2) :
    ∀ q < (1:ℝ), ∀ᶠ k : ℕ in atTop, q < ((D k).card:ℝ)/SquareResidual.w s k := by
  classical
  apply localized_replacement_rigidity s hs D U hU hUt hnear
  intro A B hA hB hB'
  have hs' : 1 < s := by linarith
  have H := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hs' (by decide : 2 ≠ 0))
  have HE : ∀ᶠ k : ℕ in atTop, (N₀:ℝ)+1 ≤ (s^k)^2 := by
    simpa only [← pow_mul,Nat.mul_comm] using (tendsto_atTop.mp H ((N₀:ℝ)+1))
  filter_upwards [hcoverage,HE] with k hk Hk t ht
  have hb : N₀ ≤ SquareResidual.b s k := by
    have H := SquareResidual.high_b s k
    exact_mod_cast (show (N₀:ℝ) ≤ SquareResidual.b s k by linarith)
  have HT : N₀ ≤ originalTarget s k t := by unfold originalTarget; omega
  obtain ⟨c,hc,u,hu⟩ := hk _ HT
  rcases hc with h|h
  · have H : ∀ c, ExteriorOffset s k c → ¬ ∃ u : ℕ, originalTarget s k t = c+u^2 := by
      exact (Finset.mem_filter.mp (show t ∈ (naturalSamples ((s^k)^2) A B).filter _ from ht)).2
    exact (H c h ⟨u,hu⟩).elim
  · exact ⟨c,h,u,hu⟩

/-- Bare eventual coverage with a cutoff allowed to depend on the block
    cannot imply any rigidity: delete that block, with no substitutes. -/
theorem deleting_one_block_keeps_eventual_coverage (s : ℝ) (hs : 4/3 ≤ s)
    (h1 : SquareResidual.b s 1 = 1) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ c u : ℕ, ExteriorOffset s k c ∧ n=c+u^2 := by
  have hs' : 1 < s := by linarith
  have Hb (i j : ℕ) (h : i ≤ j) : SquareResidual.b s i ≤ SquareResidual.b s j := by
    apply Nat.floor_mono
    have H := pow_le_pow_right₀ hs'.le h
    gcongr
  refine ⟨4*SquareResidual.b s (k+2)+4,?_⟩
  intro n hn
  let z := n/4
  let r := n%4
  let p := r%2
  let e := r/2
  have he : e≤1 := by unfold e r; omega
  have hp : p≤1 := by unfold p r; omega
  have hz : 1≤z := by unfold z; omega
  obtain ⟨j,hj,hlo,hhi⟩ := SquareResidual.scale_exists s hs h1 e z he hz
  have hjk : k<j := by
    by_contra! h
    have hb := Hb (j+2) (k+2) (by omega)
    dsimp [z] at hhi
    omega
  let M := SquareResidual.T s j
  have hM : 0<M := by
    have H := SquareResidual.wpos s hs j
    unfold SquareResidual.w at H
    omega
  have H := SquareResidual.Tsq s j
  have Hz' : z-SquareResidual.b s j<M*(M+p)+2*M := by
    have E : M^2≤M*(M+p) := by rw [pow_two]; gcongr <;> omega
    change SquareResidual.b s (j+2)-SquareResidual.b s j≤M^2 at H
    omega
  obtain ⟨t,i,_,hi,heq⟩ := SquareResidual.fill M p hM hp M (le_refl M) _ Hz'
  refine ⟨SquareResidual.lo s j+4*i,2*t+p,Or.inr (Or.inr ⟨j,hjk.ne',?_⟩),?_⟩
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  · have nsplit : n=4*z+2*e+p := by unfold z e p r; omega
    have ht : p=0 ∨ p=1 := by omega
    have hz' : z=SquareResidual.b s j+t*(t+p)+i := by omega
    have E : (2*t+p)^2=4*(t*(t+p))+p := by
      rcases ht with H|H <;> rw [H] <;> ring
    rw [nsplit,hz',E]
    unfold SquareResidual.lo
    rw [hj]
    omega

end ErdosT3
