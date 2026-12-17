import SquarePositive

namespace ErdosT3
open Filter
open scoped Topology

-- E01: arithmetic coverage of consecutive residual blocks.
def Prefix (w p d : ℕ) : Prop :=
  ∀ x : ℕ, x < d → ∃ t i : ℕ, i < w ∧ x = t*(t+p)+i

theorem prefix_fill (w p : ℕ) : ∀ j : ℕ, 2*j+p ≤ w+1 → Prefix w p (j*(j+p)+w) := by
  intro j
  induction j with
  | zero =>
    intro hj x hx
    refine ⟨0,x,?_,by simp⟩
    simpa using hx
  | succ j ih =>
    intro hj x hx
    have hs : (j+1)*(j+1+p) = j*(j+p)+(2*j+1+p) := by ring
    change x < (j+1)*(j+1+p)+w at hx
    rw [hs] at hx
    have hj' : 2*j+p ≤ w+1 := by omega
    by_cases H : x < j*(j+p)+w
    · exact ih hj' x H
    · have hstart : (j+1)*(j+1+p) ≤ x := by rw [hs]; omega
      exact ⟨j+1,x-(j+1)*(j+1+p),by omega,by omega⟩

theorem prefix_exact (w p j d : ℕ) (hgap : 2*j+p ≤ w+1)
    (hnext : w < 2*j+1+p) :
    Prefix w p d ↔ d ≤ j*(j+p)+w := by
  constructor
  · intro H
    by_contra! h
    obtain ⟨t,i,hi,he⟩ := H (j*(j+p)+w) h
    by_cases ht : t ≤ j
    · have hm : t*(t+p) ≤ j*(j+p) := Nat.mul_le_mul ht (by omega)
      omega
    · have hm : (j+1)*(j+1+p) ≤ t*(t+p) := Nat.mul_le_mul (by omega) (by omega)
      have hs : (j+1)*(j+1+p) = j*(j+p)+(2*j+1+p) := by ring
      omega
  · intro h x hx
    exact prefix_fill w p j hgap x (lt_of_lt_of_le hx h)

def Both (w d : ℕ) : Prop := Prefix w 0 d ∧ Prefix w 1 d

theorem both_even (h d : ℕ) : Both (2*h) d ↔ d ≤ h*h+2*h := by
  unfold Both
  rw [prefix_exact (2*h) 0 h d (by omega) (by omega),
      prefix_exact (2*h) 1 h d (by omega) (by omega)]
  simp only [add_zero]
  have he : h*(h+1) = h*h+h := by ring
  omega

theorem both_odd (h d : ℕ) : Both (2*h+1) d ↔ d ≤ h*(h+1)+2*h+1 := by
  unfold Both
  rw [prefix_exact (2*h+1) 0 (h+1) d (by omega) (by omega),
      prefix_exact (2*h+1) 1 h d (by omega) (by omega)]
  simp only [add_zero]
  have he : (h+1)*(h+1) = h*(h+1)+h+1 := by ring
  omega

theorem both_mono (w v d : ℕ) (h : w ≤ v) (H : Both w d) : Both v d := by
  constructor
  · intro x hx
    obtain ⟨t,i,hi,he⟩ := H.1 x hx
    exact ⟨t,i,lt_of_lt_of_le hi h,he⟩
  · intro x hx
    obtain ⟨t,i,hi,he⟩ := H.2 x hx
    exact ⟨t,i,lt_of_lt_of_le hi h,he⟩

-- Let T=h+2 (the case T=1 is separate). This is the exact three-branch law.
def minWidth (h d : ℕ) : ℕ :=
  if d ≤ (h+1)*(h+2)-1 then 2*h+1
  else if d < (h+2)*(h+2) then 2*h+2 else 2*h+3

theorem minimum_width (h d : ℕ) (hl : (h+1)*(h+1) < d)
    (hu : d ≤ (h+2)*(h+2)) :
    Both (minWidth h d) d ∧ ∀ v < minWidth h d, ¬ Both v d := by
  have he0 : (h+1)*(h+1) = h*h+2*h+1 := by ring
  have he1 : (h+1)*(h+2)-1 = h*(h+1)+2*h+1 := by
    have H : (h+1)*(h+2) = h*(h+1)+2*h+2 := by ring
    omega
  have he2 : (h+2)*(h+2) = (h+1)*(h+1)+2*(h+1)+1 := by ring
  have he3 : (h+2)*(h+2) ≤ (h+1)*(h+2)+2*(h+1)+1 := by
    have H : (h+1)*(h+2)+2*(h+1)+1 = (h+2)*(h+2)+h+1 := by ring
    omega
  by_cases H : d ≤ (h+1)*(h+2)-1
  · simp only [minWidth, if_pos H]
    constructor
    · apply (both_odd h d).2; omega
    · intro v hv Hv
      have HH := (both_even h d).1 (both_mono v (2*h) d (by omega) Hv)
      omega
  · by_cases J : d < (h+2)*(h+2)
    · simp only [minWidth, if_neg H, if_pos J]
      constructor
      · have HH := (both_even (h+1) d).2 (by omega)
        have he : 2*(h+1) = 2*h+2 := by omega
        rwa [he] at HH
      · intro v hv Hv
        have HH := (both_odd h d).1 (both_mono v (2*h+1) d (by omega) Hv)
        omega
    · simp only [minWidth, if_neg H, if_neg J]
      constructor
      · have HH := (both_odd (h+1) d).2 (by
          change d ≤ (h+1)*(h+2)+2*(h+1)+1
          exact hu.trans he3)
        have he : 2*(h+1)+1 = 2*h+3 := by omega
        rwa [he] at HH
      · intro v hv Hv
        have HH := (both_even (h+1) d).1 (both_mono v (2*(h+1)) d (by omega) Hv)
        omega

theorem minimum_width_one : Both 1 1 ∧ ¬ Both 0 1 := by
  constructor
  · exact (both_odd 0 1).2 (by decide)
  · intro H
    have HH := (both_even 0 1).1 H
    omega

-- The optimal parameter: algebraic global-minimum certificate, no calculus.
noncomputable def P (x : ℝ) : ℝ := 4/x+14+20*x+15*x^2+6*x^3+x^4

theorem constant_sq (s : ℝ) (hs : 1 < s) :
    SquareResidual.constant s ^ 2 = s^2*(s^4-1)/(s-1)^2 := by
  have hs0 : 0 ≤ s^4-1 := by
    have h2 : 1 ≤ s^2 := by nlinarith [sq_nonneg (s-1)]
    nlinarith [sq_nonneg (s^2-1)]
  unfold SquareResidual.constant SquareResidual.coef
  rw [div_pow,mul_pow,Real.sq_sqrt hs0]

theorem constant_sq_P (s : ℝ) (hs : 1 < s) : SquareResidual.constant s ^ 2 = P (s-1) := by
  rw [constant_sq s hs]
  unfold P
  have hn : s-1 ≠ 0 := by linarith
  field_simp [hn] <;> ring

theorem P_minimum (a x : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hroot : 2*a^4+7*a^3+8*a^2+2*a-2=0) : P a ≤ P x := by
  have hs : 20*a^2+30*a^3+18*a^4+4*a^5-4 = 0 := by
    calc
      _ = 2*(a+1)*(2*a^4+7*a^3+8*a^2+2*a-2) := by ring
      _ = 0 := by rw [hroot]; ring
  have E : a^2*x*(P x-P a) =
      (x-a)^2*(3*a^4*x+2*a^3*x^2+12*a^3*x+a^2*x^3+6*a^2*x^2+15*a^2*x+4)
      + x*(x-a)*(20*a^2+30*a^3+18*a^4+4*a^5-4) := by
    unfold P
    field_simp [ne_of_gt ha, ne_of_gt hx] <;> ring
  rw [hs, mul_zero, add_zero] at E
  have H : 0 ≤ a^2*x*(P x-P a) := by rw [E]; positivity
  have Hpos : 0 < a^2*x := by positivity
  by_contra! h
  have Hbad := mul_neg_of_pos_of_neg Hpos (sub_neg.mpr h)
  linarith

-- If s* is the stated algebraic root, it minimizes C globally on s>1.
theorem optimal_root (r s : ℝ) (hr : 4/3 ≤ r) (hs : 1 < s)
    (hroot : 2*r^4-r^3-r^2-r-1=0) : SquareResidual.constant r ≤ SquareResidual.constant s := by
  have hr1 : 1 < r := by linarith
  have hp : 2*(r-1)^4+7*(r-1)^3+8*(r-1)^2+2*(r-1)-2 = 0 := by
    calc
      _ = 2*r^4-r^3-r^2-r-1 := by ring
      _ = 0 := hroot
  have H := P_minimum (r-1) (s-1) (by linarith) (by linarith) hp
  rw [← constant_sq_P r hr1, ← constant_sq_P s hs] at H
  have hc : 0 < SquareResidual.constant r := by
    unfold SquareResidual.constant
    exact div_pos (mul_pos (by linarith) (SquareResidual.coef_pos r hr)) (by linarith)
  by_contra! h
  have Hbad := mul_pos (sub_pos.mpr h) (show 0 < SquareResidual.constant r + SquareResidual.constant s by
    have hs0 : 0 ≤ SquareResidual.constant s := by
      unfold SquareResidual.constant SquareResidual.coef
      exact div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by linarith)
    linarith)
  nlinarith only [H,Hbad]

-- Exact rational witness; strictly better than 27/20, without relying on decimals.
noncomputable def sr : ℝ := 1349034/1000000

lemma b1_sr : SquareResidual.b sr 1 = 1 := by
  apply Nat.floor_eq_iff (by unfold sr; positivity) |>.2
  norm_num [sr]

theorem rational_improvement :
    SquareResidual.constant sr < SquareResidual.constant (27/20) ∧
    SquareResidual.constant sr < (5876922638/1000000000 : ℝ) := by
  have H := constant_sq sr (by norm_num [sr])
  have J := constant_sq (27/20) (by norm_num)
  have hsq : SquareResidual.constant sr ^ 2 < SquareResidual.constant (27/20) ^ 2 := by
    rw [H,J]; norm_num [sr]
  have hsq' : SquareResidual.constant sr ^ 2 < (5876922638/1000000000 : ℝ)^2 := by
    rw [H]; norm_num [sr]
  have h1 : 0 ≤ SquareResidual.constant sr := by unfold SquareResidual.constant SquareResidual.coef sr; positivity
  have h2 : 0 ≤ SquareResidual.constant (27/20) := by unfold SquareResidual.constant SquareResidual.coef; positivity
  constructor
  · by_contra! hn
    have Hbad := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg h1 h2)
    nlinarith only [Hbad,hsq]
  · by_contra! hn
    have Hbad := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ SquareResidual.constant sr + 5876922638/1000000000 by linarith)
    nlinarith only [Hbad,hsq']

theorem rational_construction :
    (∀ n : ℕ, 0<n → ∃ a v : ℕ, 0<a ∧ SquareResidual.A sr a ∧ n=a+v^2) ∧
    (∃ B : ℕ, ∀ n≥B, ∃ a v : ℕ, 0<a ∧ 0<v ∧ SquareResidual.A sr a ∧ n=a+v^2) ∧
    limsup (SquareResidual.realRatio sr) atTop = SquareResidual.constant sr := by
  have hs : 4/3 ≤ sr := by norm_num [sr]
  refine ⟨?_,SquareResidual.covers_eventually_positive sr hs b1_sr,SquareResidual.limsup_real sr hs⟩
  intro n hn
  obtain ⟨a,v,ha,hv⟩ := SquareResidual.covers sr hs b1_sr n hn
  exact ⟨a,v,SquareResidual.positive_member sr hs ha,ha,hv⟩

#print axioms prefix_exact
#print axioms both_even
#print axioms both_odd
#print axioms minimum_width
#print axioms minimum_width_one
#print axioms optimal_root
#print axioms rational_improvement
#print axioms rational_construction
end ErdosT3
