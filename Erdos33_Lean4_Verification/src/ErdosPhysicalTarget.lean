import ErdosTargetOscillation
import ErdosPhysicalBox

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators ENNReal Topology

theorem rounded_past_shift_error (s : ℝ) (hs : 1 < s) (k l : ℕ) (hk : 2*(l+1) ≤ k) :
    |(SquareResidual.b s k:ℝ)-(SquareResidual.b s (k-2*(l+1)):ℝ)-(s^k)^2*pastOffset s l| ≤ 1 := by
  have H := Nat.sub_add_cancel hk
  let j := k-2*(l+1)
  have he : k = j+2*(l+1) := H.symm
  have s0 : s ≠ 0 := by linarith
  have HE : (s^k)^2 * pastOffset s l = (s^k)^2-(s^j)^2 := by
    unfold pastOffset
    have Hpow : s^k = s^j*s^(2*(l+1)) := by conv_lhs => rw [he,pow_add]
    rw [Hpow]
    field_simp [s0]
    <;> ring
  change |(SquareResidual.b s k:ℝ)-(SquareResidual.b s j:ℝ)-(s^k)^2*pastOffset s l| ≤ 1
  rw [HE,abs_le]
  constructor <;> linarith [SquareResidual.low_b s k,SquareResidual.high_b s k,
    SquareResidual.low_b s j,SquareResidual.high_b s j]

theorem sqrt_sub_error (x y B : ℝ) (hx : 0 ≤ x) (hy : 0 < y)
    (h : |x-y| ≤ B) :
    |Real.sqrt x - Real.sqrt y| ≤ B/Real.sqrt y := by
  have hp := Real.sqrt_pos.mpr hy
  apply (le_div_iff₀ hp).2
  have E : |Real.sqrt x - Real.sqrt y| * (Real.sqrt x+Real.sqrt y) = |x-y| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) hp.le),← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy.le]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg x))
    (abs_nonneg _)).trans (E ▸ h)

noncomputable def physicalTargetPhase {J : ℕ} (s : ℝ) (k : ℕ) (w : Fin J → ℝ) (z : ℝ) : ℝ :=
  ∑ l, w l * Real.sqrt (z+(SquareResidual.b s k:ℝ)-SquareResidual.b s (k-2*(l.val+1)))

theorem physical_target_rounding_error {J : ℕ} (s : ℝ) (hs : 1 < s)
    (k : ℕ) (hk : 2*J ≤ k) (w : Fin J → ℝ) (a x : ℝ) (ha : 0 < a) (hx : a ≤ x) :
    |physicalTargetPhase s k w ((s^k)^2*x) -
        s^k*shiftedPhase (fun l : Fin J => pastOffset s l.val) w x| ≤
      (∑ l, |w l|)/(s^k*Real.sqrt a) := by
  have hR : 0 < s^k := pow_pos (by linarith) _
  unfold physicalTargetPhase shiftedPhase
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l hl
  have hkl : 2*(l.val+1) ≤ k := by omega
  let D := (SquareResidual.b s k:ℝ)-SquareResidual.b s (k-2*(l.val+1))
  let C := pastOffset s l.val
  have hC : 0 < C := past_offset_positive s hs _
  have hA : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hx0 : 0 < x := ha.trans_le hx
  have HD : 0 ≤ D := by
    apply sub_nonneg.mpr
    exact_mod_cast (show SquareResidual.b s (k-2*(l.val+1)) ≤ SquareResidual.b s k from
      Nat.floor_mono (by
        have HH : s^(k-2*(l.val+1)) ≤ s^k :=
          pow_le_pow_right₀ hs.le (Nat.sub_le ..)
        gcongr))
  have HE : |(s^k)^2*x+D-(s^k)^2*(x+C)| ≤ 1 := by
    rw [show (s^k)^2*x+D-(s^k)^2*(x+C)=D-(s^k)^2*C by ring]
    exact rounded_past_shift_error s hs k l.val hkl
  have HS : Real.sqrt ((s^k)^2*(x+C)) = s^k*Real.sqrt (x+C) := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le]
  have HE' := sqrt_sub_error _ _ 1 (by positivity : 0 ≤ (s^k)^2*x+D)
    (by positivity : 0 < (s^k)^2*(x+C)) HE
  rw [HS] at HE'
  change |w l*Real.sqrt ((s^k)^2*x + (SquareResidual.b s k:ℝ) -
        SquareResidual.b s (k-2*(l.val+1)))-s^k*(w l*Real.sqrt (x+C))| ≤ _
  rw [show (s^k)^2*x+(SquareResidual.b s k:ℝ)-SquareResidual.b s (k-2*(l.val+1))=(s^k)^2*x+D by dsimp [D]; ring,
    show s^k*(w l*Real.sqrt (x+C))=w l*(s^k*Real.sqrt (x+C)) by ring, ← mul_sub, abs_mul]
  rw [show |w l|/(s^k*Real.sqrt a)=|w l| * (1/(s^k*Real.sqrt a)) by ring]
  apply mul_le_mul_of_nonneg_left (HE'.trans ?_) (abs_nonneg _)
  apply div_le_div_of_nonneg_left zero_le_one (mul_pos hR hA)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hR.le


theorem physical_target_fourier_cancellation {J : ℕ} (s : ℝ) (hs : 1 < s)
    (w : Fin J → ℝ) (hw : w ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ (t : ℝ) (N : ℕ),
      (1/s^k)^2*‖∑ j ∈ meshSlice N (fun j => t/(s^k)^2+j*(1/s^k)^2) a b, phasor
        (2*Real.pi*physicalTargetPhase s k w (t+j))‖ ≤ ε := by
  intro ε hε
  let e := fun k : ℕ => 1/s^k
  let c := fun l : Fin J => pastOffset s l.val
  let C := (2*Real.pi*(∑ l, |w l|))/Real.sqrt a
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hR (k : ℕ) : 0 < s^k := pow_pos (by linarith) _
  have he (k : ℕ) : 0 < e k := one_div_pos.mpr (hR k)
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa [e,one_div] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hs)
  have H := shifted_phase_target_fourier_cancellation a b ha hab c w
    (fun l => past_offset_positive _ hs _) ((past_offset_injective s hs).comp Fin.val_injective) hw
    e he he0 (ε/2) (by positivity)
  have HL : Tendsto (fun k : ℕ => ((b-a)+(e k)^2)*(C*e k)) atTop (𝓝 0) := by
    have H := ((he0.pow 2).const_add (b-a)).mul (he0.const_mul C)
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] using H
  filter_upwards [H,(tendsto_order.mp HL).2 (ε/2) (by positivity),
    eventually_ge_atTop (2*J)] with k Hk Hε hk t N
  let x := fun j : ℕ => t/(s^k)^2+(j:ℝ)*(e k)^2
  let S := meshSlice N x a b
  let z := fun j : ℕ => phasor (2*Real.pi*physicalTargetPhase s k w (t+j))
  let v := fun j : ℕ => phasor (2*Real.pi*(shiftedPhase c w (x j)/e k))
  have HE (j : ℕ) (hj : j ∈ S) : ‖z j-v j‖ ≤ C*e k := by
    have Hx := (mem_meshSlice.mp hj).2.1
    have H := physical_target_rounding_error s hs k hk w a (x j) ha Hx
    dsimp only [z,v]
    have H₀ : (s^k)^2*x j = t+j := by dsimp [x,e]; field_simp [(hR k).ne']
    have H₁ : shiftedPhase c w (x j)/e k = s^k*shiftedPhase c w (x j) := by dsimp [e]; field_simp [(hR k).ne']; ring
    rw [H₀] at H
    rw [H₁]
    apply (phase_lipschitz _ _).trans
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by dsimp [C,e]; ring)
  have HH := (norm_sum_le S (fun j => z j-v j)).trans (sum_le_sum HE)
  rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul] at HH
  have Hcomp : (e k)^2*‖(∑ j ∈ S,z j)-(∑ j ∈ S,v j)‖ ≤ ((b-a)+(e k)^2)*(C*e k) := by
    apply (mul_le_mul_of_nonneg_left HH (sq_nonneg _)).trans
    rw [← mul_assoc, mul_comm ((e k)^2) (S.card:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (affine_mesh_card_bound N (t/(s^k)^2) ((e k)^2) _ _ (sq_pos_of_pos (he k)) hab.le)
      (mul_nonneg hC (he k).le)
  have hnorm := norm_add_le ((∑ j ∈ S,z j)-(∑ j ∈ S,v j)) (∑ j ∈ S,v j)
  rw [sub_add_cancel] at hnorm
  change (e k)^2 * ‖∑ j ∈ S, z j‖ ≤ ε
  apply (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)).trans
  rw [mul_add]
  have Hnorm := Hk (t/(s^k)^2) N
  linarith only [Hcomp,Hε,Hnorm]


theorem physical_targets_mass (s : ℝ) (hs : 1 < s) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun k : ℕ => ((naturalSamples ((s^k)^2) a b).card:ℝ)/(s^k)^2)
      atTop (𝓝 (b-a)) := by
  have H := physical_samples_mass (s^2) (by nlinarith [sq_nonneg (s-1)] : 1 < s^2) ha hab
  simpa only [← pow_mul,Nat.mul_comm] using H

theorem physical_target_normalized_fourier {J : ℕ} (s : ℝ) (hs : 1 < s)
    (w : Fin J → ℝ) (hw : w ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun k : ℕ => ((naturalSamples ((s^k)^2) a b).card:ℝ)⁻¹ •
      ∑ j ∈ naturalSamples ((s^k)^2) a b, phasor
        (2*Real.pi*physicalTargetPhase s k w j)) atTop (𝓝 0) := by
  let S := fun k : ℕ => naturalSamples ((s^k)^2) a b
  let F := fun (k : ℕ) (j : ℕ) => phasor (2*Real.pi*physicalTargetPhase s k w j)
  have hR (k : ℕ) : 0 < (s^k)^2 := sq_pos_of_pos (pow_pos (by linarith) _)
  have H : Tendsto (fun k => (1/(s^k)^2:ℝ) • ∑ j ∈ S k, F k j) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [physical_target_fourier_cancellation s hs w hw ha hab
      (ε/2) (by positivity)] with k Hk
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs,abs_of_nonneg (one_div_pos.mpr (hR k)).le]
    apply lt_of_le_of_lt _ (show ε/2<ε by linarith)
    have HH := Hk 0 ⌈b*(s^k)^2⌉₊
    dsimp [S]
    rw [natural_samples_eq_slice ((s^k)^2) a b (hR k)]
    simpa only [zero_div,zero_add,F,div_pow,one_pow] using HH
  have HC := (physical_targets_mass s hs ha.le hab.le).inv₀ (sub_pos.mpr hab).ne'
  have HH := HC.smul H
  rw [smul_zero] at HH
  apply HH.congr
  intro k
  rw [smul_smul]
  congr 1
  dsimp only [S]
  rw [div_eq_mul_inv, mul_inv, inv_inv, one_div, mul_assoc, mul_inv_cancel₀ (hR k).ne',mul_one]

/-- Joint distribution on the target grid itself, whose width is 1/R².
    As for candidates, the statement is for a finite set of old blocks
    and fixed coordinate thresholds. -/
theorem physical_target_box_tendsto {J : ℕ} (s : ℝ) (hs : 1 < s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (q : Fin J → ℝ) (hq : ∀ l, 0 ≤ q l) :
    Tendsto (fun k : ℕ =>
      ((naturalSamples ((s^k)^2) a b).card:ℝ≥0∞)⁻¹ *
        (fractionalBoxCount (naturalSamples ((s^k)^2) a b)
          (fun (t : ℕ) (l : Fin J) => Real.sqrt
            ((t:ℝ)+(SquareResidual.b s k:ℝ)-SquareResidual.b s (k-2*(l.val+1)))) q:ℝ≥0∞))
      atTop (𝓝 (∏ l, ENNReal.ofReal (1-q l))) := by
  let S := fun k : ℕ => naturalSamples ((s^k)^2) a b
  let S' := fun k : ℕ => if (S k).Nonempty then S k else {0}
  let X := fun (k t : ℕ) (l : Fin J) => Real.sqrt
    ((t:ℝ)+(SquareResidual.b s k:ℝ)-SquareResidual.b s (k-2*(l.val+1)))
  have hS' (k : ℕ) : (S' k).Nonempty := by
    dsimp [S']
    split <;> simp_all
  have hS : ∀ᶠ k in atTop, S k = S' k := by
    have H := (tendsto_order.mp (physical_targets_mass s hs ha.le hab.le)).1 0 (sub_pos.mpr hab)
    filter_upwards [H] with k hk
    have hk' : (S k).Nonempty := Finset.card_pos.mp (by
      have hh := (div_pos_iff.mp hk)
      rcases hh with hh|hh
      · exact_mod_cast hh.1
      · have : 0 < (s^k)^2 := sq_pos_of_pos (pow_pos (by linarith) _)
        linarith [hh.2])
    exact (if_pos hk').symm
  have H (m : Fin J → ℤ) (hm : m ≠ 0) :
      Tendsto (fun k => ((S' k).card:ℝ)⁻¹ •
        ∑ t ∈ S' k, phasor (2*Real.pi*(∑ l, (m l:ℝ)*X k t l))) atTop (𝓝 0) := by
    have hw : (fun l : Fin J => (m l:ℝ)) ≠ 0 := by
      intro h
      apply hm
      ext l
      have H := congrFun h l
      simp only [Pi.zero_apply] at H ⊢
      exact_mod_cast H
    have HF := physical_target_normalized_fourier s hs _ hw ha hab
    apply HF.congr'
    exact hS.mono fun k he => by
      change ((S k).card:ℝ)⁻¹ •
        (∑ t ∈ S k, phasor (2*Real.pi*(∑ l, (m l:ℝ)*X k t l))) = _
      rw [he]
  have HH := empirical_phase_box_tendsto atTop S' hS' X q hq H
  apply HH.congr'
  exact hS.mono fun k hk => by
    change ((S' k).card:ℝ≥0∞)⁻¹ * (fractionalBoxCount (S' k) (X k) q:ℝ≥0∞) =
      ((S k).card:ℝ≥0∞)⁻¹ * (fractionalBoxCount (S k) (X k) q:ℝ≥0∞)
    rw [hk]

end ErdosT3
