import ErdosMovingCounting

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

noncomputable def oldTargetOrigin (s : ℝ) (k l t : ℕ) : ℕ :=
  t+SquareResidual.b s k-SquareResidual.b s (k-2*(l+1))

noncomputable def targetRamp (s : ℝ) (k l t : ℕ) : ℝ :=
  let Z := oldTargetOrigin s k l t
  (SquareResidual.w s (k-2*(l+1)):ℝ)/(Real.sqrt Z+(Z.sqrt:ℝ))

noncomputable def limitTargetRamp (s : ℝ) (l : ℕ) (y : ℝ) : ℝ :=
  (SquareResidual.coef s*(s^(2*(l+1)))⁻¹)/Real.sqrt (y+pastOffset s l)

theorem old_target_origin_cast (s : ℝ) (hs : 1 < s) (k l t : ℕ) :
    (oldTargetOrigin s k l t:ℝ) = t+(SquareResidual.b s k:ℝ)-SquareResidual.b s (k-2*(l+1)) := by
  have H : SquareResidual.b s (k-2*(l+1)) ≤ SquareResidual.b s k := by
    apply Nat.floor_mono
    have H := pow_le_pow_right₀ hs.le (Nat.sub_le k (2*(l+1)))
    gcongr
  unfold oldTargetOrigin
  rw [Nat.cast_sub (H.trans (Nat.le_add_left _ _)),Nat.cast_add]

theorem old_target_origin_positive (s : ℝ) (hs : 1 < s) (k l t : ℕ) (ht : 0 < t) :
    0 < oldTargetOrigin s k l t := by
  have Hmon : (SquareResidual.b s (k-2*(l+1)):ℝ) ≤ SquareResidual.b s k := by
    exact_mod_cast (show SquareResidual.b s (k-2*(l+1)) ≤ SquareResidual.b s k from by
      apply Nat.floor_mono
      have H := pow_le_pow_right₀ hs.le (Nat.sub_le k (2*(l+1)))
      gcongr)
  have Hpos : 0 < (oldTargetOrigin s k l t:ℝ) := by
    rw [old_target_origin_cast s hs]
    linarith [show 0<(t:ℝ) by exact_mod_cast ht]
  exact_mod_cast Hpos

theorem limit_target_ramp_continuous (s : ℝ) (hs : 1 < s) (l : ℕ) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (limitTargetRamp s l) (Set.Icc a b) := by
  unfold limitTargetRamp
  apply continuousOn_const.div (by fun_prop)
  intro x hx
  exact (Real.sqrt_pos.mpr (by linarith [ha,hx.1,past_offset_positive s hs l])).ne'

theorem target_ramp_uniform {J : ℕ} (s : ℝ) (hs : 4/3 ≤ s) {a b : ℝ} (ha : 0 < a) :
    ∀ η > 0, ∀ᶠ k : ℕ in atTop, ∀ t ∈ naturalSamples ((s^k)^2) a b, ∀ l : Fin J,
      |targetRamp s k l.val t-limitTargetRamp s l.val ((t:ℝ)/(s^k)^2)| ≤ η := by
  intro η hη
  classical
  have hs' : 1 < s := by linarith
  let e := fun k : ℕ => 1/s^k
  have H₀ : Tendsto e atTop (𝓝 0) := by
    simpa [e,one_div] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hs')
  let F (l : Fin J) := fun x : ℝ =>
    let P := SquareResidual.coef s*(s^(2*(l.val+1)))⁻¹
    (P+2*x)*x/a+(2*x)/Real.sqrt a+P*x^2/(a*Real.sqrt a)
  have HF (l) : Tendsto (fun k => F l (e k)) atTop (𝓝 0) := by
    have HC : Continuous (F l) := by dsimp [F]; fun_prop
    have HH := HC.continuousAt.tendsto.comp H₀
    simpa [F,Function.comp_def] using HH
  have H := eventually_all.mpr fun l : Fin J => (tendsto_order.mp (HF l)).2 η hη
  filter_upwards [H,eventually_ge_atTop (2*J)] with k hF hk t ht l
  have hR : 0 < s^k := pow_pos (by linarith) _
  have hT := (natural_sample_membership (sq_pos_of_pos hR) t).mp ht
  have hkl : 2*(l.val+1) ≤ k := by omega
  apply (target_ramp_error_physical s hs k l.val t hkl a ha hT.1).trans
  apply le_of_lt
  convert hF l using 1
  dsimp [F,e]
  ring

noncomputable def prefixGapCount {J : ℕ} (s : ℝ) (k : ℕ) (a b : ℝ) : ℕ := by
  classical
  exact ((naturalSamples ((s^k)^2) a b).filter (fun t =>
    ∀ l : Fin J, ¬ ∃ j : ℕ, j^2 ≤ oldTargetOrigin s k l.val t ∧
      oldTargetOrigin s k l.val t-j^2 < SquareResidual.w s (k-2*(l.val+1)))).card

/-- Density of the exact gap event against the last J old blocks, on
    an arbitrary positive target window. No fixed-threshold hypothesis
    and no statistical assumption enters the conclusion. -/
theorem prefix_target_gap_density {J : ℕ} (s : ℝ) (hs : 4/3 ≤ s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun k : ℕ => (prefixGapCount (J:=J) s k a b:ℝ)/(s^k)^2) atTop
      (𝓝 (∫ y in a..b, ∏ l : Fin J, max 0 (1-limitTargetRamp s l.val y))) := by
  classical
  have hs' : 1 < s := by linarith
  let R := fun k : ℕ => (s^k)^2
  have hR (k : ℕ) : 0 < R k := sq_pos_of_pos (pow_pos (by linarith) _)
  let X := fun k (t : ℕ) (l : Fin J) =>
    Real.sqrt ((t:ℝ)+(SquareResidual.b s k:ℝ)-SquareResidual.b s (k-2*(l.val+1)))
  let Q := fun k t (l : Fin J) => targetRamp s k l.val t
  let q := fun y (l : Fin J) => limitTargetRamp s l.val y
  have HQ : ContinuousOn q (Set.Icc a b) :=
    continuousOn_pi.mpr fun l => limit_target_ramp_continuous s hs' l.val a b ha
  have HN : ∀ x ∈ Set.Icc a b, ∀ i, 0 ≤ q x i := by
    intro x hx i
    dsimp [q,limitTargetRamp]
    exact div_nonneg (mul_nonneg (SquareResidual.coef_pos s hs).le (by positivity)) (Real.sqrt_nonneg _)
  have HX : ∀ A B, a ≤ A → A < B → B ≤ b → ∀ p : Fin J → ℝ, (∀ i, 0 ≤ p i) →
      Tendsto (fun k => (fractionalWeakCount (naturalSamples (R k) A B) (X k) p:ℝ)/R k)
        atTop (𝓝 ((B-A)*clippedBoxMass p)) := by
    intro A B hA hB hbb p hp
    have H := physical_targets_weak_boxes_scaled s hs' (ha.trans_le hA) hB p hp
    simpa only [X,R,clippedBoxMass,one_div,div_eq_mul_inv,mul_one,mul_comm] using H
  have HQ₀ : ∀ᶠ k : ℕ in atTop, ∀ t ∈ naturalSamples (R k) a b, ∀ i, 0 ≤ Q k t i := by
    apply Eventually.of_forall
    intro k t ht i
    dsimp [Q,targetRamp]
    positivity
  have HE := moving_weak_boxes_tendsto_integral atTop a b hab R hR X Q q HQ HN HQ₀
    (target_ramp_uniform s hs ha) HX
  apply HE.congr
  intro k
  congr 1
  exact_mod_cast (show fractionalMovingWeakCount (naturalSamples (R k) a b) (X k) (Q k) =
    prefixGapCount (J:=J) s k a b from by
      unfold fractionalMovingWeakCount prefixGapCount
      congr 1
      ext t
      simp only [Finset.mem_filter]
      refine and_congr_right (fun ht => ?_)
      have ht' := (natural_sample_membership (hR k) t).mp ht
      have Ht : 0 < t := by
        have H := (le_div_iff₀ (hR k)).mp ht'.1
        exact_mod_cast (mul_pos ha (hR k)).trans_le H
      apply forall_congr'
      intro l
      rw [old_square_window_missing_iff _ _ (old_target_origin_positive s hs' k l.val t Ht)]
      simp only [X,Q,targetRamp,old_target_origin_cast s hs'])

end ErdosT3
