import ErdosGapOneLog
import ErdosGapTwoCases
import ErdosAlgebraicOpt
import ErdosAsymmetricBest

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

theorem optimal_cost_near_rational (r : ℝ) (hr : 1 < r) (hz : optPoly r=0) :
    0 < SquareResidual.constant r ∧ SquareResidual.constant r < 147/25 := by
  have Hpos (s : ℝ) (hs : 1 < s) : 0 < SquareResidual.constant s := by
    have H := pow_lt_pow_left₀ hs zero_le_one (by decide : (4:ℕ)≠0)
    norm_num at H
    unfold SquareResidual.constant SquareResidual.coef
    exact div_pos (mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))) (by linarith)
  refine ⟨Hpos r hr,?_⟩
  have H : SquareResidual.constant (27/20) < 147/25 := by
    have HS := constant_sq (27/20) (by norm_num)
    norm_num at HS
    have HP : (SquareResidual.constant (27/20))^2 < (147/25:ℝ)^2 := by rw [HS]; norm_num
    exact lt_of_not_ge (fun h => (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) h 2)) HP)
  by_cases he : (27/20:ℝ)=r
  · rwa [he] at H
  · exact (optPoly_cost_strict r (27/20) hr (by norm_num) hz he).trans H

theorem small_load_benchmark (r q α : ℝ) (hr : 1 < r) (hz : optPoly r=0)
    (hq : 1 < q) (hα : 0<α) (hu : α≤ 1/2)
    (hD : Real.sqrt (q^2-1)=SquareResidual.constant r*α) :
    Real.log q ≤ 2*logLoss α ∧ (q≠r^2 → Real.log q < 2*logLoss α) := by
  let v := Real.sqrt q
  have hv : 1 < v := (sqrt_phase_admissible q hq).1
  have hv₀ : 0 < v := by linarith
  have hv₂ : v^2=q := Real.sq_sqrt (by linarith)
  let d := 1-1/v
  have hd : 0 < d := sub_pos.mpr ((div_lt_one hv₀).2 hv)
  have hc := (optimal_cost_near_rational r hr hz).1
  have H : SquareResidual.constant v*d=Real.sqrt (q^2-1) := by
    unfold SquareResidual.constant SquareResidual.coef d
    rw [show v^4=(v^2)^2 by ring,hv₂]
    field_simp [hv₀.ne',show v-1 ≠ 0 by linarith] <;> ring
  have H' : d ≤ α := by
    apply (mul_le_mul_left hc).mp
    rw [← hD,← H]
    by_cases h : v=r
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (optPoly_cost_strict r v hr hv hz h).le hd.le
  have H₁ : 0 < 1-α := by linarith
  have HE : Real.log (1/v) = -(Real.log q)/2 := by
    rw [one_div,Real.log_inv,← hv₂,Real.log_pow]
    norm_num <;> ring
  dsimp [d] at H'
  have Hle := Real.log_le_log H₁ (show 1-α ≤ 1/v by linarith only [H'])
  rw [HE] at Hle
  refine ⟨by unfold logLoss; linarith only [Hle],?_⟩
  intro hne
  have hvr : v≠r := fun h => hne (hv₂.symm.trans (congrArg (fun x : ℝ => x^2) h))
  have Hlt : d < α := by
    apply (mul_lt_mul_left hc).mp
    rw [← hD,← H]
    exact mul_lt_mul_of_pos_right (optPoly_cost_strict r v hr hv hz hvr) hd
  dsimp [d] at Hlt
  have HL := Real.log_lt_log H₁ (show 1-α < 1/v by linarith only [Hlt])
  rw [HE] at HL
  unfold logLoss
  linarith only [HL]

/-- Comparison for one nonempty family, with strictness away from the
    benchmark case. The capacity hypotheses are stated in polynomial form. -/
theorem individual_residual_price (r q α y β : ℝ) (g : ℕ)
    (hr : 1 < r) (hz : optPoly r=0) (hq : 1 < q) (hα : 0<α)
    (hD : Real.sqrt (q^2-1)=SquareResidual.constant r*α)
    (hy : 0 < y) (hβ : 0≤ β) (ht : 2*α*y<1) (hg : 1≤ g)
    (h1 : g=1 → β^3≤ y^4) (h2 : g=2 → β≤ y ∧ β≤ y/2+y^2)
    (h3 : 3≤ g → β≤ 3*y/4) :
    β*Real.log q ≤ logLoss (2*α*y) ∧
      (β*Real.log q=logLoss (2*α*y) →
        g=2 ∧ y=1/2 ∧ β=1/2 ∧ q=r^2) := by
  have HC := optimal_cost_near_rational r hr hz
  have hC₆ : SquareResidual.constant r < 6 := by linarith only [HC.2]
  have hD' : q^2=1+(SquareResidual.constant r*α)^2 := by
    have H := Real.sq_sqrt (show 0≤ q^2-1 by nlinarith only [hq,sq_nonneg (q-1)])
    rw [hD] at H
    linarith only [H]
  have hZ : 0 < 2*α*y := by positivity
  have hF : 0 < logLoss (2*α*y) := hZ.trans_le (logLoss_ge_self _ hZ.le ht)
  by_cases hB : β=0
  · have Hlt : β*Real.log q < logLoss (2*α*y) := by simpa [hB] using hF
    exact ⟨Hlt.le,fun h => False.elim (Hlt.ne h)⟩
  have hB₀ : 0<β := lt_of_le_of_ne hβ (Ne.symm hB)
  rcases (show g=1 ∨ g=2 ∨ 3≤ g by omega) with hG|hG|hG
  · have Hlt := gap_one_log_strict _ q α y β HC.1 HC.2 hq hα hy.le hB₀ (h1 hG) hD' ht
    exact ⟨Hlt.le,fun h => False.elim (Hlt.ne h)⟩
  · obtain ⟨hBY,hBQ⟩ := h2 hG
    by_cases hA : α≤ 1/2
    · obtain ⟨HL,HX⟩ := small_load_benchmark r q α hr hz hq hα hA hD
      obtain ⟨HB,HY⟩ := gap_two_small_comparison α y β hα hA hy hBY hBQ ht
      have HL' := mul_le_mul_of_nonneg_left HL hβ
      have HB' : β*(2*logLoss α) ≤ logLoss (2*α*y) := by nlinarith only [HB]
      refine ⟨HL'.trans HB',fun he => ⟨hG,?_,?_,?_⟩⟩
      · apply not_not.mp
        intro h
        have HH := HY h
        nlinarith only [HH,HL',he]
      · have hy' : y=1/2 := by
          apply not_not.mp
          intro h
          have HH := HY h
          nlinarith only [HH,HL',he]
        have hβ₁ : β≤ 1/2 := hBY.trans_eq hy'
        apply le_antisymm hβ₁
        apply le_of_not_gt
        intro h
        have HP := mul_lt_mul_of_pos_right h
          (hα.trans_le (logLoss_ge_self α hα.le (by linarith)))
        rw [hy',show 2*α*(1/2)=α by ring] at he
        nlinarith only [HP,he,HL']
      · apply not_not.mp
        intro h
        have HH := mul_lt_mul_of_pos_left (HX h) hB₀
        exact (HH.trans_le HB').ne he
    · have Hlt := gap_two_large_log_strict _ q α y β HC.1 hC₆ hq (lt_of_not_ge hA) hD'
          hy hB₀ hBY hBQ ht
      exact ⟨Hlt.le,fun h => False.elim (Hlt.ne h)⟩
  · have Hlt := gap_three_or_more_log_strict _ q α y β HC.1 hC₆ hq hα hD' hy.le hB₀ (h3 hG) ht
    exact ⟨Hlt.le,fun h => False.elim (Hlt.ne h)⟩

end ErdosT3
