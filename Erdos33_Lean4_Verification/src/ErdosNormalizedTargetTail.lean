import ErdosFiniteTargetDensity
import ErdosTail

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def pastOffsetSet (s : ℝ) (K : ℕ) : Finset ℕ :=
  (range (K+1)).biUnion fun j => (range (SquareResidual.w s j)).image (fun i => SquareResidual.b s j+i)

theorem past_offset_set_card (s : ℝ) (hs : 4/3 ≤ s) (K : ℕ) :
    ((pastOffsetSet s K).card:ℝ) ≤ ((2*SquareResidual.coef s+4)*s/(s-1))*s^K := by
  have hs' : 1 < s := by linarith
  have hC : 0 ≤ 2*SquareResidual.coef s+4 := by linarith [SquareResidual.coef_pos s hs]
  have H (j : ℕ) : (SquareResidual.w s j:ℝ) ≤ (2*SquareResidual.coef s+4)*s^j := by
    have H₁ := (abs_le.mp (SquareResidual.width_error s hs j)).2
    have H₂ := one_le_pow₀ hs'.le (n := j)
    nlinarith only [H₁,H₂]
  have HC : (pastOffsetSet s K).card ≤ ∑ j ∈ range (K+1), SquareResidual.w s j := by
    unfold pastOffsetSet
    exact (card_biUnion_le).trans (sum_le_sum fun j _ => card_image_le.trans_eq (card_range _))
  have HC' : ((pastOffsetSet s K).card:ℝ) ≤ ∑ j ∈ range (K+1), (SquareResidual.w s j:ℝ) := by
    exact_mod_cast HC
  apply HC'.trans
  apply (sum_le_sum (f:=fun j => (SquareResidual.w s j:ℝ)) (g:=fun j => (2*SquareResidual.coef s+4)*s^j)
    (fun j _ => H j)).trans
  rw [← mul_sum,geom_sum_eq hs'.ne',pow_succ]
  calc
    _ ≤ (2*SquareResidual.coef s+4)*(s^K*s/(s-1)) := by gcongr <;> linarith
    _ = _ := by ring

noncomputable def targetTailHits (s : ℝ) (k K : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (naturalSamples ((s^k)^2) a b).filter
    (fun t => ∃ c ∈ pastOffsetSet s K, ∃ u : ℕ, t+SquareResidual.b s k = c+u^2)

/-- A deterministic tail bound on the target grid, uniform even in the
    prefix length J. It allows all earlier offsets (including the other
    parity) when forming the upper bound. -/
theorem target_tail_card_bound (s : ℝ) (hs : 4/3 ≤ s) (k J : ℕ) (hk : 2*J ≤ k)
    (a b : ℝ) (hb : 0 < b+1) :
    ((targetTailHits s k (k-2*J) a b).card:ℝ)/(s^k)^2 ≤
      ((2*SquareResidual.coef s+4)*s/(s-1))*(Real.sqrt (b+1)+2)*(s^(2*J))⁻¹ := by
  classical
  let R := s^k
  let M := Real.sqrt (b+1)
  let K := k-2*J
  let T := targetTailHits s k K a b
  let W := T.image (fun t => t+SquareResidual.b s k)
  let D := ⌈M*R⌉₊
  let C := (2*SquareResidual.coef s+4)*s/(s-1)
  have hs' : 1 < s := by linarith
  have hs0 : 0 < s := by linarith
  have hR : 0 < R := pow_pos hs0 _
  have hR₁ : 1 ≤ R := one_le_pow₀ hs'.le
  have hM : 0 < M := Real.sqrt_pos.mpr hb
  have hC : 0 ≤ C := by
    dsimp [C]
    have Hp := SquareResidual.coef_pos s hs
    have Hd : 0 < s-1 := sub_pos.mpr hs'
    positivity
  have HH : ∀ n ∈ W, ∃ c ∈ pastOffsetSet s K, ∃ u ≤ D, n = c+u^2 := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨htt,c,hc,u,hu⟩ := Finset.mem_filter.mp ht
    have ht' := (natural_sample_membership (sq_pos_of_pos hR) t).mp htt
    have Htu := (div_lt_iff₀ (sq_pos_of_pos hR)).mp ht'.2
    have hU : (u:ℝ)^2 ≤ (b+1)*R^2 := by
      have HP := congrArg (fun n : ℕ => (n:ℝ)) hu
      push_cast at HP
      have HK := SquareResidual.low_b s k
      have Hc : 0 ≤ (c:ℝ) := Nat.cast_nonneg _
      dsimp [R] at Htu ⊢
      linarith only [Htu,HP,HK,Hc]
    have HR : (u:ℝ) ≤ M*R := by
      have H := Real.sqrt_le_sqrt hU
      rw [Real.sqrt_sq (Nat.cast_nonneg _),Real.sqrt_mul hb.le,Real.sqrt_sq hR.le] at H
      exact H
    exact ⟨c,hc,u,Nat.cast_le.mp (HR.trans (Nat.le_ceil _)),hu⟩
  have HCW : W.card = T.card := Finset.card_image_of_injective T (fun x y h => by omega)
  have HT' := square_window_tail_card (pastOffsetSet s K) W D HH
  rw [HCW] at HT'
  have HT : (T.card:ℝ) ≤ (pastOffsetSet s K).card*((D:ℝ)+1) := by exact_mod_cast HT'
  have HD : (D:ℝ)+1 ≤ (M+2)*R := by
    have H := Nat.ceil_lt_add_one (mul_nonneg hM.le hR.le)
    dsimp [D]
    nlinarith only [H,hR₁]
  have HC := past_offset_set_card s hs K
  have Hmul := mul_le_mul HC HD (by positivity : 0 ≤ (D:ℝ)+1)
    (mul_nonneg hC (pow_nonneg hs0.le _))
  have Hpow : s^K*s^(2*J) = R := by rw [← pow_add,Nat.sub_add_cancel hk]
  change (T.card:ℝ)/R^2 ≤ C*(M+2)*(s^(2*J))⁻¹
  apply (div_le_div_of_nonneg_right (HT.trans Hmul) (sq_nonneg _)).trans_eq
  have HE : s^K = R*(s^(2*J))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero _ hs0.ne')).mpr Hpow
  change (C*s^K*((M+2)*R))/R^2 = C*(M+2)*(s^(2*J))⁻¹
  rw [HE]
  field_simp [hR.ne',pow_ne_zero _ hs0.ne']
  <;> ring

end ErdosT3
