import ErdosGapLogComparison
import ErdosBenchmark

namespace ErdosT3

theorem optimum_cost_decimal (s : ℝ) (hs : 1<s) (hz : optPoly s=0) :
    (58769226378/10000000000:ℝ) < SquareResidual.constant s ∧
    SquareResidual.constant s < 58769226379/10000000000 := by
  let l : ℝ := 1349034456561/1000000000000
  let u : ℝ := 1349034456562/1000000000000
  let f := SquareResidual.constant s
  obtain ⟨hl,hu⟩ := optimum_root_interval s hs hz
  change l<s at hl
  change s<u at hu
  have hl₀ : 0<l-1 := by norm_num [l]
  have hu₀ : 0<u-1 := by norm_num [u]
  have hs₀ : 0<s-1 := sub_pos.mpr hs
  have lpos : 0<l := by linarith
  have spos : 0<s := by linarith
  have lg : 0≤l^4-1 := by norm_num [l]
  have sg : 0≤s^4-1 := sub_nonneg.mpr (one_le_pow₀ hs.le)
  have fpos : 0<f := (optimal_cost_near_rational s hs hz).1
  have eq := constant_sq s hs
  change f^2=_ at eq
  have M (x y : ℝ) (hx : 0≤x) (h : x≤y) (h₁ : 0≤x^4-1) :
      x^2*(x^4-1)≤y^2*(y^4-1) :=
    mul_le_mul (pow_le_pow_left₀ hx h 2)
      (sub_le_sub_right (pow_le_pow_left₀ hx h 4) _)
      h₁ (sq_nonneg _)
  have lower : l^2*(l^4-1)/(u-1)^2 ≤ f^2 := by
    rw [eq]
    exact div_le_div₀ (by positivity) (M l s lpos.le hl.le lg) (by positivity)
      (pow_le_pow_left₀ hs₀.le (sub_le_sub_right hu.le _) 2)
  have upper : f^2 ≤ u^2*(u^4-1)/(l-1)^2 := by
    rw [eq]
    exact div_le_div₀ (by positivity) (M s u spos.le hu.le sg) (by positivity)
      (pow_le_pow_left₀ hl₀.le (sub_le_sub_right hl.le _) 2)
  constructor
  · have H : (58769226378/10000000000:ℝ)^2 < f^2 := (show
        (58769226378/10000000000:ℝ)^2 < l^2*(l^4-1)/(u-1)^2 by norm_num [l,u]).trans_le lower
    exact lt_of_not_ge (fun h => (not_lt_of_ge (pow_le_pow_left₀ fpos.le h 2)) H)
  · have H : f^2 < (58769226379/10000000000:ℝ)^2 := upper.trans_lt (by norm_num [l,u])
    exact lt_of_not_ge (fun h => (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) h 2)) H)

theorem reference_cost_decimal :
    (66603813535/10000000000:ℝ) < SquareResidual.referenceCost ∧
    SquareResidual.referenceCost < 66603813536/10000000000 := by
  let v := SquareResidual.referenceCost
  have hpos : 0 ≤ SquareResidual.golden := by unfold SquareResidual.golden; positivity
  have g2 : SquareResidual.golden^2=SquareResidual.golden+1 := by
    unfold SquareResidual.golden
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  have g3 : SquareResidual.golden^3=2*SquareResidual.golden+1 := by rw [pow_succ,g2]; nlinarith
  have g4 : SquareResidual.golden^4=3*SquareResidual.golden+2 := by rw [pow_succ,g3]; nlinarith
  have g5 : SquareResidual.golden^5=5*SquareResidual.golden+3 := by rw [pow_succ,g4]; nlinarith
  have hv : v^2=22+10*Real.sqrt 5 := by
    unfold v SquareResidual.referenceCost
    rw [mul_pow,Real.sq_sqrt (pow_nonneg hpos _),g5]
    unfold SquareResidual.golden
    ring
  have h₁ : (2236067977499/1000000000000:ℝ) ≤ Real.sqrt 5 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h₂ : Real.sqrt 5 ≤ (2236067977500/1000000000000:ℝ) :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have H₁ : (66603813535/10000000000:ℝ)^2 < v^2 := by rw [hv]; nlinarith only [h₁]
  have H₂ : v^2 < (66603813536/10000000000:ℝ)^2 := by rw [hv]; nlinarith only [h₂]
  have vn : 0≤v := by unfold v SquareResidual.referenceCost; positivity
  exact ⟨lt_of_not_ge (fun h => (not_lt_of_ge (pow_le_pow_left₀ vn h 2)) H₁),
    lt_of_not_ge (fun h => (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) h 2)) H₂)⟩

theorem reference_relative_difference_enclosure (s : ℝ) (hs : 1<s) (hz : optPoly s=0) :
    (1176/100:ℝ) < 100*(1-SquareResidual.constant s/SquareResidual.referenceCost) ∧
    100*(1-SquareResidual.constant s/SquareResidual.referenceCost) < 1177/100 := by
  obtain ⟨cl,cu⟩ := optimum_cost_decimal s hs hz
  obtain ⟨vl,vu⟩ := reference_cost_decimal
  have vpos : 0<SquareResidual.referenceCost := by linarith
  have H₁ := (div_lt_iff₀ vpos).2 (show SquareResidual.constant s <
      (8824/10000:ℝ)*SquareResidual.referenceCost by linarith only [cu,vl])
  have H₂ := (lt_div_iff₀ vpos).2 (show
      (8823/10000:ℝ)*SquareResidual.referenceCost < SquareResidual.constant s by linarith only [cl,vu])
  constructor <;> linarith only [H₁,H₂]

end ErdosT3
