import ErdosMomentFinal

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

noncomputable def subsetMoment (A' : ℕ → Prop) (X : ℕ) : ℝ :=
  ∑ a ∈ subsetCountSet A' X, (truncRoots X a:ℝ)

theorem moment_deleted_identity (s : ℝ) (A' : ℕ → Prop)
    (hsub : ∀ a, A' a → SquareResidual.A s a) (X : ℕ) :
    residualMoment s X-subsetMoment A' X =
      ∑ a ∈ deletedBelow s A' X, (truncRoots X a:ℝ) := by
  classical
  have Hsub : subsetCountSet A' X ⊆ SquareResidual.countSet s X := by
    intro a ha
    obtain ⟨hl,hh⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hl,hsub a hh⟩
  have Hdel : SquareResidual.countSet s X \ subsetCountSet A' X = deletedBelow s A' X := by
    ext a
    simp only [Finset.mem_sdiff,SquareResidual.countSet,subsetCountSet,deletedBelow,Finset.mem_filter]
    tauto
  have H := Finset.sum_sdiff (f:=fun a => (truncRoots X a:ℝ)) Hsub
  change _+subsetMoment A' X=residualMoment s X at H
  rw [Hdel] at H
  linarith only [H]

theorem normalized_moment_removal_zero (s : ℝ) (hs : 4/3≤ s) (A' : ℕ → Prop)
    (hsub : ∀ a, A' a → SquareResidual.A s a)
    (N : ℕ) (hcover : ∀ n ≥ N, ∃ d : ℕ, A' d ∧ ∃ t : ℕ, n=d+t^2) :
    Tendsto (fun X : ℕ => (residualMoment s X-subsetMoment A' X)/(X:ℝ)) atTop (𝓝 0) := by
  have H := (deletion_density_zero s hs A' hsub N hcover).const_mul 2
  simp only [mul_zero] at H
  refine squeeze_zero' (Filter.Eventually.of_forall (fun X => ?_)) ?_ H
  · rw [moment_deleted_identity s A' hsub]
    positivity
  filter_upwards [eventually_ge_atTop 1] with X hX
  rw [moment_deleted_identity s A' hsub]
  have HS : (∑ a ∈ deletedBelow s A' X, (truncRoots X a:ℝ))≤
      ((deletedBelow s A' X).card:ℝ)*(Real.sqrt X+1) := by
    calc
      _ ≤ ∑ a ∈ deletedBelow s A' X, (Real.sqrt X+1) := by
        apply Finset.sum_le_sum
        intro a ha
        have H₀ := (trunc_roots_sqrt_error X a).2
        have HU := Real.sqrt_le_sqrt (sub_le_self (X:ℝ) (Nat.cast_nonneg a))
        split_ifs at H₀ <;> linarith only [H₀,HU]
      _ = _ := by simp [nsmul_eq_mul]; ring
  have Hx₁ : (1:ℝ)≤ X := by exact_mod_cast hX
  have hR : 0 < Real.sqrt (X:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have he : (Real.sqrt (X:ℝ))^2=X := Real.sq_sqrt (Nat.cast_nonneg X)
  have H₁ : 1≤ Real.sqrt (X:ℝ) := by simpa using Real.sqrt_le_sqrt Hx₁
  apply (div_le_iff₀ (by linarith : 0<(X:ℝ))).2
  apply (HS.trans (mul_le_mul_of_nonneg_left (show Real.sqrt (X:ℝ)+1≤ 2*Real.sqrt X by linarith) (by positivity))).trans_eq
  rw [← he]
  field_simp [hR.ne']
  nlinarith only [congrArg (fun z : ℝ => 2*((deletedBelow s A' X).card:ℝ)*z) he]

theorem residual_profile_preserved_by_eventual_cover (s : ℝ) (hs : 4/3≤ s) (A' : ℕ → Prop)
    (hsub : ∀ a, A' a → SquareResidual.A s a)
    (N : ℕ) (hcover : ∀ n ≥ N, ∃ d : ℕ, A' d ∧ ∃ t : ℕ, n=d+t^2)
    (u : ℕ → ℝ) (x : ℝ) (hx : x∈Set.Icc 1 s)
    (Hu : Tendsto u atTop (𝓝 x)) (hU : ∀ᶠ k in atTop, u k∈Set.Icc 1 s) :
    Tendsto (fun k : ℕ => subsetMoment A' (momentCut s u k)/(momentCut s u k:ℝ))
      atTop (𝓝 (momentProfile s x)) := by
  have H := (normalized_moment_removal_zero s hs A' hsub N hcover).comp (moment_cut_growth s hs u hU)
  have PH := (residual_first_moment_profile s hs u x hx Hu hU).sub H
  rw [sub_zero] at PH
  refine PH.congr (fun k => ?_)
  dsimp only [Function.comp_apply]
  rw [← sub_div]
  congr 1
  ring

end ErdosT3
