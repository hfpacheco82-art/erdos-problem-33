import ErdosFiniteTargetDensity

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

noncomputable def oldCandidateOrigin (s : ℝ) (k l p d t : ℕ) : ℕ :=
  t^2+p*t+d-SquareResidual.b s (k-2*(l+1))

noncomputable def candidateRamp (s : ℝ) (k l p d t : ℕ) : ℝ :=
  let Z := oldCandidateOrigin s k l p d t
  (SquareResidual.w s (k-2*(l+1)):ℝ)/(Real.sqrt Z+(Z.sqrt:ℝ))

theorem inv_sqrt_lipschitz_positive (a v z P : ℝ) (ha : 0 < a)
    (hv : a^2 ≤ v) (hz : a^2 ≤ z) (hP : 0 ≤ P) :
    |P/Real.sqrt v-P/Real.sqrt z| ≤ (P*|v-z|)/a^3 := by
  let r := Real.sqrt v
  let t := Real.sqrt z
  have hr : a ≤ r := by
    have H := Real.sqrt_le_sqrt hv
    rwa [Real.sqrt_sq ha.le] at H
  have ht : a ≤ t := by
    have H := Real.sqrt_le_sqrt hz
    rwa [Real.sqrt_sq ha.le] at H
  have hr0 := ha.trans_le hr
  have ht0 := ha.trans_le ht
  have hvr : 0 < v := (sq_pos_of_pos ha).trans_le hv
  have hzr : 0 < z := (sq_pos_of_pos ha).trans_le hz
  have H := sqrt_sub_error v z |v-z| hvr.le hzr le_rfl
  change |P/r-P/t| ≤ _
  rw [show P/r-P/t = P*(t-r)/(r*t) by field_simp [hr0.ne',ht0.ne'];ring,
    abs_div,abs_mul,abs_of_nonneg hP,abs_sub_comm t r,abs_of_nonneg (mul_nonneg hr0.le ht0.le)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H hP) (by positivity)).trans
  rw [show P*(|v-z|/t)/(r*t)=P*|v-z|/(r*t*t) by ring]
  have hd : a*a*a ≤ r*t*t := mul_le_mul
    (mul_le_mul hr ht ha.le hr0.le) ht ha.le (mul_nonneg hr0.le ht0.le)
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos ha _) (by simpa [pow_three,mul_assoc] using hd)

theorem old_candidate_cast_eventual {J : ℕ} (s : ℝ) (hs : 1 < s)
    (p d : ℕ → ℕ) (hu : Tendsto (fun k => ((d k:ℝ)-SquareResidual.b s k)/(s^k)^2) atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop, ∀ (l : Fin J) (t : ℕ),
      (oldCandidateOrigin s k l.val (p k) (d k) t:ℝ) =
        (t:ℝ)^2+p k*t+d k-SquareResidual.b s (k-2*(l.val+1)) := by
  let u := fun k : ℕ => (d k:ℝ)-SquareResidual.b s k
  let C := fun k (l : Fin J) => ((d k:ℝ)-SquareResidual.b s (k-2*(l.val+1)))/(s^k)^2
  have HC (l) : Tendsto (fun k => C k l) atTop (𝓝 (pastOffset s l.val)) := by
    refine (physical_old_block_shift_limit s hs (l.val+1) u hu).congr ?_
    intro k
    dsimp [C,u]
    ring
  have HP := eventually_all.mpr fun l : Fin J =>
    (tendsto_order.mp (HC l)).1 0 (past_offset_positive s hs l.val)
  filter_upwards [HP] with k hk l t
  have hr : 0 < (s^k)^2 := sq_pos_of_pos (pow_pos (by linarith) _)
  have H : SquareResidual.b s (k-2*(l.val+1)) ≤ d k := by
    have h := (lt_div_iff₀ hr).mp (hk l)
    exact_mod_cast (sub_nonneg.mp (by linarith : 0 ≤ (d k:ℝ)-SquareResidual.b s (k-2*(l.val+1))))
  dsimp [oldCandidateOrigin]
  rw [Nat.cast_sub (H.trans (Nat.le_add_left _ _)),Nat.cast_add,Nat.cast_add,Nat.cast_pow,Nat.cast_mul]

theorem candidate_ramp_uniform {J : ℕ} (s : ℝ) (hs : 4/3 ≤ s)
    (p d : ℕ → ℕ) (hp : ∀ k, p k ≤ 1)
    (hu : Tendsto (fun k => ((d k:ℝ)-SquareResidual.b s k)/(s^k)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ η > 0, ∀ᶠ k : ℕ in atTop, ∀ t ∈ naturalSamples (s^k) a b, ∀ l : Fin J,
      |candidateRamp s k l.val (p k) (d k) t-limitTargetRamp s l.val (((t:ℝ)/s^k)^2)| ≤ η := by
  intro η hη
  have hs' : 1 < s := by linarith
  let e := fun k : ℕ => 1/s^k
  let u := fun k : ℕ => (d k:ℝ)-SquareResidual.b s k
  let C := fun k (l : Fin J) => ((d k:ℝ)-SquareResidual.b s (k-2*(l.val+1)))/(s^k)^2
  let P := fun (l : Fin J) => SquareResidual.coef s*(s^(2*(l.val+1)))⁻¹
  have hR (k : ℕ) : 0 < s^k := pow_pos (by linarith) _
  have hP (l) : 0 ≤ P l := mul_nonneg (SquareResidual.coef_pos s hs).le (by positivity)
  have HC (l) : Tendsto (fun k => C k l) atTop (𝓝 (pastOffset s l.val)) := by
    refine (physical_old_block_shift_limit s hs' (l.val+1) u hu).congr ?_
    intro k
    dsimp [C,u]
    ring
  have HP := eventually_all.mpr fun l : Fin J =>
    (tendsto_order.mp (HC l)).1 0 (past_offset_positive s hs' l.val)
  have H₀ : Tendsto e atTop (𝓝 0) := by
    simpa [e,one_div] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hs')
  let F (l : Fin J) := fun x : ℝ =>
    (P l+2*x)*x/a^2+2*x/a+P l*x^2/a^3
  have HF (l) : Tendsto (fun k => F l (e k)) atTop (𝓝 0) := by
    have HC' : Continuous (F l) := by dsimp [F]; fun_prop
    simpa [F,Function.comp_def] using HC'.continuousAt.tendsto.comp H₀
  let D := fun (k : ℕ) (l : Fin J) => b*e k+|C k l-pastOffset s l.val|
  have HD (l) : Tendsto (fun k => P l*D k l/a^3) atTop (𝓝 0) := by
    have H₁ := (HC l).sub_const (pastOffset s l.val)
    rw [sub_self] at H₁
    have H₂ := tendsto_zero_iff_norm_tendsto_zero.mp H₁
    have H := (((H₀.const_mul b).add H₂).const_mul (P l)).div_const (a^3)
    simpa only [D,Real.norm_eq_abs,mul_zero,zero_add,zero_div] using H
  filter_upwards [HP, old_candidate_cast_eventual (J:=J) s hs' p d hu,
    eventually_ge_atTop (2*J),
    eventually_all.mpr (fun l : Fin J => (tendsto_order.mp (HF l)).2 (η/2) (by positivity)),
    eventually_all.mpr (fun l : Fin J => (tendsto_order.mp (HD l)).2 (η/2) (by positivity))] with
    k hC hcast hk hF hD t ht l
  let x := (t:ℝ)/s^k
  let Z := oldCandidateOrigin s k l.val (p k) (d k) t
  let v := x^2+(p k:ℝ)*e k*x+C k l
  let z := x^2+pastOffset s l.val
  have hx := (natural_sample_membership (hR k) t).mp ht
  have Hx : a^2 ≤ x^2 := by gcongr; exact hx.1
  have hv : a^2 ≤ v := by
    dsimp [v]
    have HH : 0 ≤ (p k:ℝ)*e k*x := by
      exact mul_nonneg (by dsimp [e]; positivity) (ha.le.trans hx.1)
    linarith [hC l]
  have hz : a^2 ≤ z := by dsimp [z]; linarith [past_offset_positive s hs' l.val]
  have hZ : (Z:ℝ) = (s^k)^2*v := by
    rw [hcast l t]
    dsimp [v,x,e,C]
    field_simp [(hR k).ne']
    <;> ring
  have hZa : a^2*(s^k)^2 ≤ (Z:ℝ) := by
    rw [hZ,mul_comm (a^2)]
    gcongr
  have hZpos : 0 < Z := by
    have H := (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos (hR k))).trans_le hZa
    exact_mod_cast H
  have hkl : 2*(l.val+1) ≤ k := by omega
  have HA := square_ramp_stability Z (SquareResidual.w s (k-2*(l.val+1))) hZpos
    (s^k) (a^2) v (P l) (hR k) (sq_pos_of_pos ha) hv (hP l) hZa
    (by rw [hZ,sub_self,abs_zero]; norm_num) (normalized_past_width_error s hs k l.val hkl)
  have HA' : |candidateRamp s k l.val (p k) (d k) t-P l/Real.sqrt v| ≤ F l (e k) := by
    dsimp only [candidateRamp]
    refine HA.trans_eq ?_
    rw [Real.sqrt_sq ha.le]
    dsimp [F,e]
    ring
  have hV : |v-z| ≤ D k l := by
    have Hb : (p k:ℝ)*e k*x ≤ b*e k := by
      have HB : (p k:ℝ) ≤ 1 := by exact_mod_cast hp k
      have HX : 0 ≤ x := ha.le.trans hx.1
      have HE : 0 ≤ e k := by dsimp [e]; positivity
      have HT := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left HX HB).trans hx.2.le) HE
      linarith only [HT, show (p k:ℝ)*e k*x=(p k:ℝ)*x*e k by ring]
    have h0 : 0 ≤ (p k:ℝ)*e k*x := mul_nonneg (by dsimp [e]; positivity) (ha.le.trans hx.1)
    dsimp [v,z,D]
    rw [show x^2+(p k:ℝ)*e k*x+C k l-(x^2+pastOffset s l.val) =
      (p k:ℝ)*e k*x+(C k l-pastOffset s l.val) by ring]
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg h0]; linarith)
  have HB := (inv_sqrt_lipschitz_positive a v z (P l) ha hv hz (hP l)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (hP l)) (by positivity))
  change |candidateRamp s k l.val (p k) (d k) t-P l/Real.sqrt z| ≤ η
  exact ((abs_sub_le _ (P l/Real.sqrt v) _).trans (add_le_add HA' HB)).trans
    (by linarith [hF l,hD l])


noncomputable def prefixCandidateGapCount {J : ℕ} (s : ℝ) (k p d : ℕ) (a b : ℝ) : ℕ := by
  classical
  exact ((naturalSamples (s^k) a b).filter (fun t =>
    ∀ l : Fin J, ¬ ∃ j : ℕ, j^2 ≤ oldCandidateOrigin s k l.val p d t ∧
      oldCandidateOrigin s k l.val p d t-j^2 < SquareResidual.w s (k-2*(l.val+1)))).card

theorem prefix_candidate_gap_density {J : ℕ} (s : ℝ) (hs : 4/3 ≤ s)
    (p d : ℕ → ℕ) (hp : ∀ k, p k ≤ 1)
    (hu : Tendsto (fun k => ((d k:ℝ)-SquareResidual.b s k)/(s^k)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun k : ℕ => (prefixCandidateGapCount (J:=J) s k (p k) (d k) a b:ℝ)/s^k) atTop
      (𝓝 (∫ x in a..b, ∏ l : Fin J, max 0 (1-limitTargetRamp s l.val (x^2)))) := by
  classical
  have hs' : 1 < s := by linarith
  let R := fun k : ℕ => s^k
  have hR (k : ℕ) : 0 < R k := pow_pos (by linarith) _
  let P := fun k : ℕ => (p k:ℝ)
  let u := fun k : ℕ => (d k:ℝ)-SquareResidual.b s k
  let X := fun k (t : ℕ) (l : Fin J) =>
    Real.sqrt ((t:ℝ)^2+P k*t+(SquareResidual.b s k:ℝ)+u k-SquareResidual.b s (k-2*(l.val+1)))
  let Q := fun k t (l : Fin J) => candidateRamp s k l.val (p k) (d k) t
  let q := fun x (l : Fin J) => limitTargetRamp s l.val (x^2)
  have HQ : ContinuousOn q (Set.Icc a b) := by
    refine continuousOn_pi.mpr fun l =>
      (limit_target_ramp_continuous s hs' l.val (a^2) (b^2) (sq_pos_of_pos ha)).comp
        (by fun_prop) ?_
    intro x hx
    change a^2 ≤ x^2 ∧ x^2 ≤ b^2
    exact ⟨pow_le_pow_left₀ ha.le hx.1 _,pow_le_pow_left₀ (ha.le.trans hx.1) hx.2 _⟩
  have HN : ∀ x ∈ Set.Icc a b, ∀ i, 0 ≤ q x i := by
    intro x hx i
    dsimp [q,limitTargetRamp]
    exact div_nonneg (mul_nonneg (SquareResidual.coef_pos s hs).le (by positivity)) (Real.sqrt_nonneg _)
  have HX : ∀ A B, a ≤ A → A < B → B ≤ b → ∀ r : Fin J → ℝ, (∀ i, 0 ≤ r i) →
      Tendsto (fun k => (fractionalWeakCount (naturalSamples (R k) A B) (X k) r:ℝ)/R k)
        atTop (𝓝 ((B-A)*clippedBoxMass r)) := by
    intro A B hA hB hbb r hr
    have H := physical_candidates_weak_boxes_scaled s hs' (ha.trans_le hA) hB P u
      (fun k => ⟨Nat.cast_nonneg _,by change (p k:ℝ) ≤ 1; exact_mod_cast hp k⟩) hu r hr
    simpa only [X,R,clippedBoxMass,one_div,div_eq_mul_inv,mul_one,mul_comm] using H
  have HQ₀ : ∀ᶠ k : ℕ in atTop, ∀ t ∈ naturalSamples (R k) a b, ∀ i, 0 ≤ Q k t i := by
    apply Eventually.of_forall
    intro k t ht i
    dsimp [Q,candidateRamp]
    positivity
  have HE := moving_weak_boxes_tendsto_integral atTop a b hab R hR X Q q HQ HN HQ₀
    (candidate_ramp_uniform s hs p d hp hu ha hab) HX
  apply HE.congr'
  filter_upwards [old_candidate_cast_eventual (J:=J) s hs' p d hu] with k hcast
  congr 1
  exact_mod_cast (show fractionalMovingWeakCount (naturalSamples (R k) a b) (X k) (Q k) =
    prefixCandidateGapCount (J:=J) s k (p k) (d k) a b from by
      unfold fractionalMovingWeakCount prefixCandidateGapCount
      congr 1
      ext t
      simp only [Finset.mem_filter]
      refine and_congr_right (fun ht => ?_)
      have ht' := (natural_sample_membership (hR k) t).mp ht
      have Ht : 0 < (t:ℝ) := (mul_pos ha (hR k)).trans_le ((le_div_iff₀ (hR k)).mp ht'.1)
      apply forall_congr'
      intro l
      have Hdiff : 0 ≤ (d k:ℝ)-SquareResidual.b s (k-2*(l.val+1)) := by
        have HE := hcast l 0
        simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add] at HE
        rw [← HE]
        positivity
      have hZ : 0 < oldCandidateOrigin s k l.val (p k) (d k) t := by
        suffices HH : 0 < (oldCandidateOrigin s k l.val (p k) (d k) t:ℝ) by exact_mod_cast HH
        rw [hcast l t]
        have HH : 0 ≤ (p k:ℝ)*(t:ℝ) := by positivity
        linarith [sq_pos_of_pos Ht]
      rw [old_square_window_missing_iff _ _ hZ]
      dsimp only [X,Q,candidateRamp]
      rw [hcast l t]
      have E : (t:ℝ)^2+P k*(t:ℝ)+(SquareResidual.b s k:ℝ)+u k-SquareResidual.b s (k-2*(l.val+1)) =
          (t:ℝ)^2+(p k:ℝ)*t+d k-SquareResidual.b s (k-2*(l.val+1)) := by dsimp [P,u]; ring
      rw [E])

end ErdosT3
