import ErdosGapProfile
import ErdosLocalWindow

namespace ErdosT3

open Filter
open scoped Topology

/-- Abstract density/capacity comparison. It does not assert that physical
    targets satisfy either analytic limit. It expresses liminf by all strict
    eventual lower bounds and keeps the counting certificate explicit. -/
theorem density_capacity_transfer (holes cap size R : ℕ → ℝ) (A B : ℝ)
    (hR : ∀ᶠ k in atTop, 0<R k)
    (hsize : ∀ᶠ k in atTop, 0≤size k)
    (hc : ∀ᶠ k in atTop, holes k ≤ size k*cap k)
    (hA : Tendsto (fun k => holes k/(R k)^2) atTop (𝓝 A))
    (hB : ∀ M>B, ∀ᶠ k in atTop, cap k/R k ≤ M)
    (hBp : 0<B) (c : ℝ) (hca : c < A/B) :
    ∀ᶠ k in atTop, c < size k/R k := by
  by_cases hc0 : c < 0
  · filter_upwards [hR,hsize] with k hk hs
    exact hc0.trans_le (div_nonneg hs hk.le)
  · have hc0' : 0≤c := le_of_not_gt hc0
    have EX : ∃ M>B, 0<M ∧ c*M<A := by
      have hh := (lt_div_iff₀ hBp).mp hca
      rcases eq_or_lt_of_le hc0' with heq|hp
      · refine ⟨B+1,by linarith,by linarith,?_⟩
        rw [← heq,zero_mul] at hh ⊢
        exact hh
      · have hb : B < A/c := (lt_div_iff₀ hp).mpr (by simpa [mul_comm] using hh)
        refine ⟨(B+A/c)/2,by linarith,by linarith,?_⟩
        calc
          _ = ((B+A/c)/2)*c := mul_comm _ _
          _ < A := (lt_div_iff₀ hp).mp (by linarith)
    obtain ⟨M,hMB,hM0,hM⟩ := EX
    filter_upwards [hR,hsize,hc,hB M hMB,hA.eventually (Ioi_mem_nhds hM)] with k hk hs hcover hcap hholes
    have hp : cap k ≤ M*R k := (div_le_iff₀ hk).mp hcap
    have H := hcover.trans (mul_le_mul_of_nonneg_left hp hs)
    have H' : c*M*(R k)^2 < holes k := (lt_div_iff₀ (sq_pos_of_pos hk)).mp hholes
    apply (lt_div_iff₀ hk).mpr
    apply lt_of_mul_lt_mul_right _ (show 0≤M*R k by positivity)
    nlinarith only [H,H']

/-- Asymptotic bridge for the exact isolated-window bound. G is the
    normalization scale (√d in E02); the hypotheses on R,H are geometric,
    not statements about the unknown covering sizes. -/
theorem isolated_window_transfer (A : ℕ → Finset ℕ) (L H R U : ℕ → ℕ) (G : ℕ → ℝ)
    (hG : ∀ᶠ k in atTop, 0<G k) (hHR : ∀ᶠ k in atTop, 0<H k ∧ 0<R k)
    (hU : ∀ᶠ k in atTop, ∀ a ∈ A k, a≤U k)
    (hL : ∀ᶠ k in atTop, U k+(R k)^2≤L k)
    (hcover : ∀ᶠ k in atTop, ∀ n ∈ Finset.Ico (L k) (L k+H k),
      ∃ a∈A k, ∃ t : ℕ, n=a+t^2)
    (hscale : Tendsto (fun k => (R k:ℝ)/G k) atTop (𝓝 1))
    (hthin : Tendsto (fun k => (R k:ℝ)/(H k:ℝ)) atTop (𝓝 0)) :
    ∀ c : ℝ, c<2 → ∀ᶠ k in atTop, c < (A k).card/G k := by
  intro c hc
  have Hlim : Tendsto (fun k => (2*((R k:ℝ)/G k))/(1+2*((R k:ℝ)/(H k:ℝ)))) atTop (𝓝 2) := by
    have N := hscale.const_mul (2:ℝ)
    have D := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add (hthin.const_mul (2:ℝ))
    simpa using N.div D (by norm_num : (1:ℝ)+2*0≠0)
  filter_upwards [hG,hHR,hU,hL,hcover,Hlim.eventually (Ioi_mem_nhds hc)] with k hk hhr hu hl hcov Hk
  obtain ⟨hH,hR⟩ := hhr
  have hHd : 0<(H k:ℝ) := by exact_mod_cast hH
  have hRd : 0<(R k:ℝ) := by exact_mod_cast hR
  have hz : (1:ℝ)+2*((R k:ℝ)/(H k:ℝ)) ≠ 0 := by positivity
  have Hcover := local_isolated_cover_real (A k) (L k) (H k) (R k) (U k) hR hu hl hcov
  have hH' : ((H k:ℝ)+2*(R k:ℝ))≠0 := by positivity
  have HE : (2*((R k:ℝ)/G k))/(1+2*((R k:ℝ)/(H k:ℝ))) =
      ((2*(R k:ℝ)*(H k:ℝ))/((H k:ℝ)+2*(R k:ℝ)))/G k := by
    field_simp [hz,hH',ne_of_gt hk,ne_of_gt hHd]
    <;> ring
  exact (HE ▸ Hk).trans_le (div_le_div_of_nonneg_right Hcover hk.le)

#print axioms density_capacity_transfer
#print axioms isolated_window_transfer
end ErdosT3
