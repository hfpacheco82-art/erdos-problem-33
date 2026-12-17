import SquareResidual
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.GeomSum

namespace SquareResidual
noncomputable section
open Filter Finset
open scoped BigOperators Topology

def coef (s : ℝ) : ℝ := Real.sqrt (s^4-1)
def constant (s : ℝ) : ℝ := s*coef s/(s-1)
def sumw (s : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range (k+1), (w s i:ℝ)

lemma coef_pos (s : ℝ) (hs : 4/3≤s) : 0<coef s := by
  apply Real.sqrt_pos.2
  have H := pow_le_pow_left₀ (show 0≤(4/3:ℝ) by norm_num) hs 4
  norm_num at H
  linarith

lemma width_error (s : ℝ) (hs : 4/3≤s) (k : ℕ) :
    |(w s k:ℝ)-2*coef s*s^k|≤4 := by
  have SP : 0<s := by linarith
  let d := b s (k+2)-b s k
  let x := s^k
  let y := coef s*x
  let r := Real.sqrt d
  have hx : 0<x := by dsimp [x]; positivity
  have hy : 0≤y := (mul_pos (coef_pos s hs) hx).le
  have hr : 0≤r := Real.sqrt_nonneg _
  have E : (s^(k+2))^2 = x^2*s^4 := by dsimp [x]; rw [pow_add]; ring
  have hy2 : y^2 = x^2*(s^4-1) := by
    have H : (coef s)^2=s^4-1 := Real.sq_sqrt (Real.sqrt_pos.1 (coef_pos s hs)).le
    dsimp [y]
    rw [mul_pow,H]
    ring
  have hr2 : r^2=(d:ℝ) := Real.sq_sqrt (by positivity)
  have hc : (d:ℝ)= (b s (k+2):ℝ)-b s k := Nat.cast_sub (b_jump s hs k).le
  have hd : |r^2-y^2|≤1 := by
    rw [hr2,hc,hy2]
    have L := low_b s (k+2)
    have U := high_b s (k+2)
    have L' : (b s k:ℝ)≤x^2 := low_b s k
    have U' : x^2<(b s k:ℝ)+1 := high_b s k
    rw [E] at L U
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have BR := abs_le.mp hd
  have hr_y : |r-y|≤1 := by
    apply abs_le.mpr
    constructor
    · by_contra! h
      have m := mul_pos (show 0<y-r-1 by linarith) (show 0<y+r by linarith)
      nlinarith only [m,BR.1,hr,h]
    · by_contra! h
      have m := mul_pos (show 0<r-y-1 by linarith) (show 0<y+r by linarith)
      nlinarith only [m,BR.2,hy,h]
  have TL : r≤(T s k:ℝ) := Nat.le_ceil _
  have TU : (T s k:ℝ)<r+1 := Nat.ceil_lt_add_one hr
  obtain ⟨L,U⟩:=abs_le.mp hr_y
  unfold w
  push_cast
  dsimp [y,x] at L U
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma lo_error (s : ℝ) (k : ℕ) : |(lo s k:ℝ)-4*(s^k)^2|≤4 := by
  have hp : (k%2:ℕ)≤1 := by omega
  have H : ((k%2:ℕ):ℝ)≤1 := by exact_mod_cast hp
  unfold lo
  push_cast
  exact abs_le.mpr ⟨by linarith [high_b s k,show (0:ℝ)≤(k%2:ℕ) by positivity],
    by linarith [low_b s k]⟩

lemma hi_error (s : ℝ) (hs : 4/3≤s) (k : ℕ) :
    |(hi s k:ℝ)-4*(s^k)^2|≤20+8*coef s*s^k := by
  obtain ⟨L,U⟩:=abs_le.mp (lo_error s k)
  have b := (abs_le.mp (width_error s hs k)).2
  have hw : (w s k-1:ℕ)≤w s k := Nat.sub_le ..
  have H : (hi s k:ℝ)≤(lo s k:ℝ)+4*(w s k:ℝ) := by
    exact_mod_cast (show hi s k≤lo s k+4*w s k by unfold hi; omega)
  have I : (lo s k:ℝ)≤hi s k := by exact_mod_cast (show lo s k≤hi s k by unfold hi; omega)
  exact abs_le.mpr ⟨by linarith [mul_nonneg (coef_pos s hs).le (show 0≤s^k by positivity)],
    by linarith⟩

lemma sumw_error (s : ℝ) (hs : 4/3≤s) (k : ℕ) :
    |sumw s k-2*coef s*((s^(k+1)-1)/(s-1))|≤4*((k:ℝ)+1) := by
  have h : s≠1 := by linarith
  have eq : sumw s k-2*coef s*((s^(k+1)-1)/(s-1)) =
      ∑ i ∈ range (k+1), ((w s i:ℝ)-2*coef s*s^i) := by
    rw [sum_sub_distrib,←mul_sum,geom_sum_eq h]
    rfl
  rw [eq]
  calc
    _ ≤ ∑ i ∈ range (k+1), |(w s i:ℝ)-2*coef s*s^i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ range (k+1), (4:ℝ) := sum_le_sum (fun i _ => width_error s hs i)
    _ = _ := by simp; ring

lemma separated (s : ℝ) (hs : 4/3≤s) :
    ∀ᶠ k : ℕ in atTop, hi s k < lo s (k+1) := by
  have SP : 0<s := by linarith
  have SM : 1<s := by linarith
  have hpow := tendsto_pow_atTop_atTop_of_one_lt SM
  have hsq : 1≤s^2-0.7 := by nlinarith
  have H : ∀ᶠ k : ℕ in atTop, max 10 (100*coef s) ≤ s^k := tendsto_atTop.1 hpow _
  filter_upwards [H] with k hk
  let x := s^k
  have h10 : 10≤x := (le_max_left _ _).trans hk
  have h100 : 100*coef s≤x := (le_max_right _ _).trans hk
  have H1 := (abs_le.mp (hi_error s hs k)).2
  have H2 := (abs_le.mp (lo_error s (k+1))).1
  rw [pow_succ] at H2
  have hx : 0≤x := by linarith
  have J : (hi s k:ℝ)<lo s (k+1) := by
    change (hi s k:ℝ)-4*x^2≤20+8*coef s*x at H1
    change -4≤(lo s (k+1):ℝ)-4*(x*s)^2 at H2
    have hs2 : (17/10:ℝ)≤s^2 := by linarith
    have hB := mul_nonneg (sub_nonneg.mpr hs2) (sq_nonneg x)
    have hC := mul_nonneg hx (sub_nonneg.mpr h100)
    have hD := mul_nonneg (sub_nonneg.mpr h10) hx
    nlinarith only [H1,H2,hB,hC,hD,h10]
  exact_mod_cast J

theorem constants_4_3 : constant (4/3) = 20*Real.sqrt 7/9 := by
  unfold constant coef
  have H : ((4/3:ℝ)^4-1)= (5/9)^2*7 := by norm_num
  rw [H,Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num : (0:ℝ)≤5/9)]
  ring

theorem constants_27_20 : constant (27/20) = 27*Real.sqrt 371441/2800 := by
  unfold constant coef
  have H : ((27/20:ℝ)^4-1)= (1/400)^2*371441 := by norm_num
  rw [H,Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num : (0:ℝ)≤1/400)]
  ring

#print axioms width_error
#print axioms sumw_error
#print axioms separated
#print axioms constants_4_3
#print axioms constants_27_20
end
end SquareResidual
