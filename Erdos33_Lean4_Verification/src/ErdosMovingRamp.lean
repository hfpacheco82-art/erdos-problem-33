import ErdosPhysicalWeakBox
import SquareEstimates

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators ENNReal Topology

theorem normalized_past_width_error (s : ℝ) (hs : 4/3 ≤ s) (k l : ℕ) (hk : 2*(l+1) ≤ k) :
    |(SquareResidual.w s (k-2*(l+1)):ℝ)/(2*s^k)-SquareResidual.coef s*(s^(2*(l+1)))⁻¹| ≤ 2/s^k := by
  let j := k-2*(l+1)
  have he : k = j+2*(l+1) := (Nat.sub_add_cancel hk).symm
  have H := SquareResidual.width_error s hs j
  have hR : 0 < s^k := pow_pos (by linarith) _
  have s0 : s ≠ 0 := by linarith
  have Hpow : s^k = s^j*s^(2*(l+1)) := by conv_lhs => rw [he,pow_add]
  have HE : SquareResidual.coef s*(s^(2*(l+1)))⁻¹ = (2*SquareResidual.coef s*s^j)/(2*s^k) := by
    rw [Hpow]
    field_simp [s0]
    ring
  change |(SquareResidual.w s j:ℝ)/(2*s^k)-_| ≤ _
  rw [HE,← sub_div,abs_div,abs_of_pos (by positivity : 0<2*s^k)]
  calc
    _ ≤ 4/(2*s^k) := div_le_div_of_nonneg_right H (by positivity)
    _ = _ := by ring

/-- Stable ramp on any window bounded away from zero. The result uses
    an explicit width error and an explicit radicand error, so it
    applies on either physical mesh. -/
theorem square_ramp_stability (z w : ℕ) (hz : 0 < z)
    (R a v P : ℝ) (hR : 0 < R) (ha : 0 < a) (hv : a ≤ v) (hP : 0 ≤ P)
    (hZ : a*R^2 ≤ (z:ℝ))
    (hδ : |(z:ℝ)-R^2*v| ≤ 1) (hW : |(w:ℝ)/(2*R)-P| ≤ 2/R) :
    |(w:ℝ)/(Real.sqrt z+(z.sqrt:ℝ))-P/Real.sqrt v| ≤
      ((P+2/R)/(a*R)) + (2/R)/Real.sqrt a + P/(a*Real.sqrt a*R^2) := by
  have hA : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hV : 0 < Real.sqrt v := Real.sqrt_pos.mpr (ha.trans_le hv)
  have hZ' : 0 < Real.sqrt (z:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hz)
  have hZA : R*Real.sqrt a ≤ Real.sqrt (z:ℝ) := by
    have H := Real.sqrt_le_sqrt hZ
    rw [mul_comm a, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le] at H
    exact H
  have hVA : Real.sqrt a ≤ Real.sqrt v := Real.sqrt_le_sqrt hv
  have hδ' := sqrt_sub_error (z:ℝ) (R^2*v) 1 (by positivity)
    (mul_pos (sq_pos_of_pos hR) (ha.trans_le hv)) hδ
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le] at hδ'
  have h0 := sqrt_ramp_threshold_uniform_error z w hz
  let r := Real.sqrt (z:ℝ)
  let t := Real.sqrt v
  let W := (w:ℝ)/(2*R)
  have hWW : W ≤ P+2/R := by linarith [(abs_le.mp hW).2]
  have h₁ : |(w:ℝ)/(r+(z.sqrt:ℝ))-w/(2*r)| ≤ (P+2/R)/(a*R) := by
    rw [abs_of_nonneg h0.1]
    apply h0.2.trans
    have H : (w:ℝ)/(2*(z:ℝ)) ≤ (w:ℝ)/(2*(a*R^2)) := by
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg w) (by positivity)
        (by linarith only [hZ])
    apply H.trans
    have E : 2*(a*R^2) = (2*R)*(a*R) := by ring
    rw [show (w:ℝ)/(2*(a*R^2))=W/(a*R) by dsimp [W]; simp only [E,div_eq_mul_inv,mul_inv,mul_assoc]]
    exact div_le_div_of_nonneg_right hWW (by positivity)
  have h₂ : |(w:ℝ)/(2*r)-P/(r/R)| ≤ (2/R)/Real.sqrt a := by
    rw [show (w:ℝ)/(2*r) = W/(r/R) by dsimp [W]; field_simp [hR.ne',hZ'.ne'];ring,
      ← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ r/R)]
    have HE : Real.sqrt a ≤ r/R := (le_div_iff₀ hR).mpr (by simpa [mul_comm] using hZA)
    exact (div_le_div_of_nonneg_right hW (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hA HE)
  have h₃ : |P/(r/R)-P/t| ≤ P/(a*Real.sqrt a*R^2) := by
    have hrt : |r-R*t| ≤ 1/(R*t) := hδ'
    have hDen : a*Real.sqrt a*R^2 ≤ r*t*(R*t) := by
      have Hrt := mul_le_mul hZA hVA (by positivity : 0 ≤ Real.sqrt a) hZ'.le
      calc
        _ = (Real.sqrt a)^2*Real.sqrt a*R^2 := by rw [Real.sq_sqrt ha.le]
        _ = (R*Real.sqrt a*Real.sqrt a)*(R*Real.sqrt a) := by ring
        _ ≤ _ := mul_le_mul Hrt (mul_le_mul_of_nonneg_left hVA hR.le) (by positivity) (by positivity)
    rw [show P/(r/R)-P/t = P*(R*t-r)/(r*t) by field_simp [hZ'.ne',hV.ne',hR.ne']; ring,
      abs_div, abs_mul, abs_sub_comm (R*t) r, abs_of_nonneg hP, abs_of_pos (by positivity : 0<r*t)]
    have H := mul_le_mul_of_nonneg_left hrt hP
    apply (div_le_div_of_nonneg_right H (by positivity)).trans
    rw [show P*(1/(R*t))/(r*t)=P/(r*t*(R*t)) by ring]
    exact div_le_div_of_nonneg_left hP (by positivity) hDen
  have H := (abs_sub_le ((w:ℝ)/(r+(z.sqrt:ℝ))) ((w:ℝ)/(2*r)) (P/t)).trans
    (add_le_add h₁ ((abs_sub_le ((w:ℝ)/(2*r)) (P/(r/R)) (P/t)).trans (add_le_add h₂ h₃)))
  linarith only [H]


theorem target_ramp_error_physical (s : ℝ) (hs : 4/3 ≤ s) (k l t₀ : ℕ) (hk : 2*(l+1) ≤ k)
    (a : ℝ) (ha : 0 < a) (ht : a ≤ (t₀:ℝ)/(s^k)^2) :
    let j := k-2*(l+1)
    let z := t₀+SquareResidual.b s k-SquareResidual.b s j
    let P := SquareResidual.coef s*(s^(2*(l+1)))⁻¹
    |(SquareResidual.w s j:ℝ)/(Real.sqrt z+(z.sqrt:ℝ))-
      P/Real.sqrt ((t₀:ℝ)/(s^k)^2+pastOffset s l)| ≤
        (P+2/s^k)/(a*s^k)+(2/s^k)/Real.sqrt a+P/(a*Real.sqrt a*(s^k)^2) := by
  dsimp only
  let j := k-2*(l+1)
  let z := t₀+SquareResidual.b s k-SquareResidual.b s j
  let P := SquareResidual.coef s*(s^(2*(l+1)))⁻¹
  let v := (t₀:ℝ)/(s^k)^2+pastOffset s l
  have hs' : 1 < s := by linarith
  have hR : 0 < s^k := pow_pos (by linarith) _
  have ht' := (le_div_iff₀ (sq_pos_of_pos hR)).mp ht
  have hmon : SquareResidual.b s j ≤ SquareResidual.b s k := by
    apply Nat.floor_mono
    have H : s^j ≤ s^k := pow_le_pow_right₀ hs'.le (Nat.sub_le ..)
    gcongr
  have hz : (z:ℝ) = t₀+(SquareResidual.b s k:ℝ)-SquareResidual.b s j := by
    dsimp [z]
    rw [Nat.cast_sub (hmon.trans (Nat.le_add_left _ _)),Nat.cast_add]
  have hZ : a*(s^k)^2 ≤ (z:ℝ) := by
    rw [hz]
    have h : (SquareResidual.b s j:ℝ) ≤ SquareResidual.b s k := by exact_mod_cast hmon
    linarith
  have hZpos : 0 < z := by
    have h := (mul_pos ha (sq_pos_of_pos hR)).trans_le hZ
    exact_mod_cast h
  have hv : a ≤ v := ht.trans (le_add_of_nonneg_right (past_offset_positive s hs' l).le)
  have hδ : |(z:ℝ)-(s^k)^2*v| ≤ 1 := by
    rw [hz]
    have E : (s^k)^2*v = (t₀:ℝ)+(s^k)^2*pastOffset s l := by
      dsimp [v]
      rw [mul_add,mul_comm ((s^k)^2),div_mul_cancel₀ _ (sq_pos_of_pos hR).ne']
    rw [E,show (t₀:ℝ)+(SquareResidual.b s k:ℝ)-SquareResidual.b s j -
      (t₀+(s^k)^2*pastOffset s l) = (SquareResidual.b s k:ℝ)-SquareResidual.b s j-(s^k)^2*pastOffset s l by ring]
    exact rounded_past_shift_error s hs' k l hk
  have hP : 0 ≤ P := mul_nonneg (SquareResidual.coef_pos s hs).le (by positivity)
  exact square_ramp_stability z (SquareResidual.w s j) hZpos (s^k) a v P hR ha hv hP hZ hδ
    (normalized_past_width_error s hs k l hk)

end ErdosT3
