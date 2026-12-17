import ErdosMomentOscillation
import ErdosMomentTransport

namespace ErdosT3

open Set Filter Finset
open scoped Topology

theorem moment_image_nondegenerate_interval {s : ℝ} (hs : 1<s) :
    ∃ a b : ℝ, a<b ∧ momentProfile s '' Icc 1 s = Icc a b := by
  let D := Icc (1:ℝ) s
  let F := momentProfile s
  have H := (moment_profile_analytic hs).2.1
  have hD : D.Nonempty := ⟨1,le_rfl,hs.le⟩
  obtain ⟨a, ha, hamin⟩ := isCompact_Icc.exists_isMinOn hD H
  obtain ⟨b, hb, hbmax⟩ := isCompact_Icc.exists_isMaxOn hD H
  obtain ⟨u,hu,hu'⟩ := moment_profile_strict_rise hs
  have hlt : F a<F b := ((hamin (show (1:ℝ)∈D from ⟨le_rfl,hs.le⟩)).trans_lt hu').trans_le (hbmax hu)
  refine ⟨F a,F b,hlt,?_⟩
  apply Set.Subset.antisymm
  · rintro y ⟨z,hz,rfl⟩
    exact ⟨hamin hz,hbmax hz⟩
  · exact isPreconnected_Icc.intermediate_value ha hb H

/-- Deleting an admissible set of parcels cannot change any limit point
    of the normalized accumulated representation count. -/
theorem subset_first_moment_cluster_exact (s : ℝ) (hs : 4/3≤s) (A' : ℕ → Prop)
    (hsub : ∀ a, A' a → SquareResidual.A s a)
    (N : ℕ) (hcover : ∀ n ≥ N, ∃ d : ℕ, A' d ∧ ∃ t : ℕ, n=d+t^2)
    (L : ℝ) :
    (∃ X : ℕ → ℕ, Tendsto X atTop atTop ∧
      Tendsto (fun n => subsetMoment A' (X n)/(X n:ℝ)) atTop (𝓝 L)) ↔
      L ∈ momentProfile s '' Icc 1 s := by
  rw [← first_moment_cluster_exact s hs L]
  have HE := normalized_moment_removal_zero s hs A' hsub N hcover
  constructor
  · rintro ⟨X,hX,hL⟩
    refine ⟨X,hX,?_⟩
    have H := hL.add (HE.comp hX)
    rw [add_zero] at H
    exact H.congr (fun n => by dsimp [Function.comp_def]; rw [← add_div]; congr 1; ring)
  · rintro ⟨X,hX,hL⟩
    refine ⟨X,hX,?_⟩
    have H := hL.sub (HE.comp hX)
    rw [sub_zero] at H
    exact H.congr (fun n => by dsimp [Function.comp_def]; rw [← sub_div]; congr 1; ring)

end ErdosT3
