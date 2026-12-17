import ErdosCollision
import Mathlib.NumberTheory.Harmonic.Bounds

namespace ErdosT3
open Finset
open scoped BigOperators

private def ramp (a b : ℝ) (i : ℕ) : ℝ := max 0 (a-b*i)

/-- Left and right rectangular sums for a nonnegative affine ramp are
    compared by an exact telescoping quadratic potential. -/
theorem ramp_sum_bounds (a b : ℝ) (hb : 0 < b) (N : ℕ)
    (hN : a ≤ b*N) :
    (max 0 a)^2 / (2*b) ≤ ∑ i ∈ range N, ramp a b i ∧
    (∑ i ∈ range N, ramp a b i) ≤ (max 0 a)^2 / (2*b) + max 0 a := by
  let f := ramp a b
  have hf (i : ℕ) : 0 ≤ f i := le_max_left _ _
  have hstep (i : ℕ) : f (i+1) = max 0 (f i-b) := by
    change max 0 (a-b*(↑(i+1:ℕ))) = max 0 (max 0 (a-b*i)-b)
    push_cast
    by_cases H : 0 ≤ a-b*(i:ℝ)
    · rw [max_eq_right H]; congr 1 <;> ring
    · rw [max_eq_left (le_of_not_ge H), max_eq_left (by linarith : 0-b≤0)]
      rw [max_eq_left (by nlinarith : a-b*((i:ℝ)+1)≤0)]
  have hs (i : ℕ) :
      2*b*f (i+1) ≤ (f i)^2-(f (i+1))^2 ∧
      (f i)^2-(f (i+1))^2 ≤ 2*b*f i := by
    rw [hstep i]
    by_cases H : 0 ≤ f i-b
    · rw [max_eq_right H]; constructor <;> nlinarith [sq_nonneg b]
    · rw [max_eq_left (le_of_not_ge H)]
      constructor
      · nlinarith
      · have := mul_nonneg (hf i) (show 0 ≤ 2*b-f i by linarith)
        nlinarith
  have HH (n : ℕ) :
      2*b*((∑ i ∈ range n, f i)-f 0+f n) ≤ (f 0)^2-(f n)^2 ∧
      (f 0)^2-(f n)^2 ≤ 2*b*(∑ i ∈ range n, f i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      obtain ⟨hl,hu⟩ := hs n
      constructor <;> linarith [ih.1,ih.2,hl,hu]
  have h0 : f 0 = max 0 a := by simp [f,ramp]
  have hn : f N = 0 := max_eq_left (sub_nonpos.mpr hN)
  obtain ⟨hl,hu⟩ := HH N
  rw [h0, hn] at hl hu
  change _ ≤ (∑ i ∈ range N, f i) ∧ (∑ i ∈ range N, f i) ≤ _
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2*b)).2
    linarith
  · have H := (le_div_iff₀ (by positivity : 0 < 2*b)).2
        (show ((∑ i ∈ range N, f i)-max 0 a)*(2*b) ≤ (max 0 a)^2 by linarith)
    linarith


private def collisionRow (w p h : ℕ) : ℝ :=
  ∑ t ∈ range w, ((w-h*(2*t+h+p):ℕ):ℝ)

theorem collision_row_bounds (w p h : ℕ) (hh : 1 ≤ h) :
    (w:ℝ)^2/(4*h) - w*((h:ℝ)+p)/2 ≤ collisionRow w p h ∧
    collisionRow w p h ≤ (w:ℝ)^2/(4*h) + w := by
  let a : ℝ := w-(h:ℝ)*(h+p)
  let A : ℝ := max 0 a
  let b : ℝ := 2*h
  have hp : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have hw : (0:ℝ) ≤ w := Nat.cast_nonneg _
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hb : 0 < b := by dsimp [b]; positivity
  have hD : 0 ≤ (h:ℝ)*((h:ℝ)+p) := by positivity
  have hA₀ : 0 ≤ A := le_max_left _ _
  have hA₁ : A ≤ w := max_le hw (by dsimp [a]; linarith)
  have hA₂ : a ≤ A := le_max_right _ _
  have hN : a ≤ b*w := by
    dsimp [a,b]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ h-1 by linarith) hw]
  have H := ramp_sum_bounds a b hb w hN
  have he : collisionRow w p h = ∑ t ∈ range w, ramp a b t := by
    unfold collisionRow
    apply sum_congr rfl
    intro t _
    have E : a-b*(t:ℝ) = (w:ℝ) - ((h*(2*t+h+p):ℕ):ℝ) := by
      unfold a b
      push_cast
      ring
    rw [ramp,E]
    by_cases H : h*(2*t+h+p) ≤ w
    · rw [Nat.cast_sub H, max_eq_right (sub_nonneg.mpr (by exact_mod_cast H))]
    · have H' : w ≤ h*(2*t+h+p) := le_of_lt (lt_of_not_ge H)
      rw [Nat.sub_eq_zero_of_le H',Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast H'))]
  have hsq : A^2 ≤ (w:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hA₁) (show 0≤(w:ℝ)+A by linarith)]
  have hs : (w:ℝ)^2-A^2 ≤ 2*w*((h:ℝ)*(h+p)) := by
    have H₁ := mul_le_mul_of_nonneg_right (show (w:ℝ)-A ≤ h*((h:ℝ)+p) by dsimp [a] at hA₂; linarith)
      (show 0 ≤ (w:ℝ)+A by linarith)
    have H₂ := mul_le_mul_of_nonneg_left (show (w:ℝ)+A ≤ 2*w by linarith) hD
    nlinarith
  have hd : (0:ℝ) < 4*h := by positivity
  rw [he]
  change A^2/(2*b) ≤ _ ∧ _ ≤ A^2/(2*b)+A at H
  have hb' : (2*b:ℝ) = 4*h := by dsimp [b]; ring
  rw [hb'] at H
  constructor
  · apply le_trans _ H.1
    have e : (w:ℝ)^2/(4*h) - w*((h:ℝ)+p)/2 =
        ((w:ℝ)^2-2*w*((h:ℝ)*(h+p)))/(4*h) := by field_simp [show (h:ℝ) ≠ 0 by positivity] <;> ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hd)
  · exact H.2.trans (add_le_add (div_le_div_of_nonneg_right hsq (le_of_lt hd)) hA₁)

/-- The quadratic-error harmonic approximation holds for either parity. -/
theorem collision_harmonic_error (w p : ℕ) (hw : 2 ≤ w) (hp : p ≤ 1) :
    (w:ℝ)^2/4 * (harmonic w.sqrt : ℝ) - (w:ℝ)^2 ≤ internalEnergy w p ∧
    (internalEnergy w p : ℝ) ≤ (w:ℝ)^2/4 * (harmonic w.sqrt : ℝ) + (w:ℝ)^2 := by
  let m := w.sqrt
  have hm₀ : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro hz; have H := Nat.lt_succ_sqrt w; dsimp [m] at hz; rw [hz] at H; omega)
  have hm₂ : m*m ≤ w := Nat.sqrt_le w
  have hm₁ : m < w := by
    by_contra! h
    have hh := Nat.mul_le_mul h h
    have he := hh.trans hm₂
    nlinarith
  have hw' : (0:ℝ) ≤ w := Nat.cast_nonneg _
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm₀
  have hp' : (p:ℝ) ≤ 1 := by exact_mod_cast hp
  have hm₂' : (m:ℝ)*(m:ℝ) ≤ w := by exact_mod_cast hm₂
  have hmw : (m:ℝ) ≤ w := by exact_mod_cast hm₁.le
  have hrw : (internalEnergy w p : ℝ) = ∑ h ∈ Icc 1 m, collisionRow w p h := by
    rw [internal_energy_count]
    push_cast
    change (∑ h ∈ Ico 1 w, collisionRow w p h) = _
    symm
    apply sum_subset
    · intro h hh
      obtain ⟨hl,hu⟩ := mem_Icc.mp hh
      exact mem_Ico.mpr ⟨hl,hu.trans_lt hm₁⟩
    · intro h hh hnot
      have hh' : m < h := by
        by_contra! H
        exact hnot (mem_Icc.mpr ⟨(mem_Ico.mp hh).1,H⟩)
      have hd := (Nat.lt_succ_sqrt w).le.trans (Nat.mul_le_mul (Nat.succ_le_of_lt hh') (Nat.succ_le_of_lt hh'))
      unfold collisionRow
      apply sum_eq_zero
      intro t _
      have H := hd.trans (Nat.mul_le_mul_left h (show h≤2*t+h+p by omega))
      simp [Nat.sub_eq_zero_of_le H]
  have hcard : (Icc 1 m).card = m := by simp
  have hid : (∑ h ∈ Icc 1 m, (w:ℝ)^2/(4*h)) = (w:ℝ)^2/4 * (harmonic m : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    ring
  have hbounds (h : ℕ) (hh : h ∈ Icc 1 m) :
      (w:ℝ)^2/(4*h) - w*m ≤ collisionRow w p h ∧
      collisionRow w p h ≤ (w:ℝ)^2/(4*h) + w*m := by
    obtain ⟨hlo,hhi⟩ := collision_row_bounds w p h (mem_Icc.mp hh).1
    have H : (h:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hh).2
    have hl := mul_le_mul_of_nonneg_left (show (h:ℝ)+p ≤ 2*m by linarith) hw'
    have hu := mul_le_mul_of_nonneg_left hm' hw'
    constructor <;> linarith
  have hL := sum_le_sum (fun h hh => (hbounds h hh).1)
  have hU := sum_le_sum (fun h hh => (hbounds h hh).2)
  rw [sum_sub_distrib,hid,sum_const,hcard,nsmul_eq_mul] at hL
  rw [sum_add_distrib,hid,sum_const,hcard,nsmul_eq_mul] at hU
  have hE := mul_le_mul_of_nonneg_left hm₂' hw'
  rw [hrw]
  constructor <;> nlinarith


/-- Internal collision energy, with an explicit uniform remainder for both
    parities. The counting variable is integer; the error is a real bound. -/
theorem internal_energy_log_error (w p : ℕ) (hw : 2 ≤ w) (hp : p ≤ 1) :
    |(internalEnergy w p : ℝ) - (w:ℝ)^2/8 * Real.log w| ≤ 5/4*(w:ℝ)^2 := by
  let m := w.sqrt
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro hz; have H := Nat.lt_succ_sqrt w; dsimp [m] at hz; rw [hz] at H; omega)
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have hw₀ : (0:ℝ) < w := by exact_mod_cast (show 0<w by omega)
  have hL : (Real.log w)/2 ≤ (harmonic m : ℝ) := by
    have H₀ : (w:ℝ) ≤ ((m:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' w).le
    have H := Real.log_le_log hw₀ H₀
    rw [Real.log_pow] at H
    exact (show (Real.log w)/2 ≤ Real.log ((m:ℝ)+1) by norm_num at H; linarith).trans
      (by simpa using log_add_one_le_harmonic m)
  have hU : (harmonic m : ℝ) ≤ Real.log w/2+1 := by
    have H₀ : (m:ℝ)^2 ≤ w := by exact_mod_cast (Nat.sqrt_le' w)
    have H := Real.log_le_log (show (0:ℝ)<(m:ℝ)^2 by positivity) H₀
    rw [Real.log_pow] at H
    have HH := harmonic_le_one_add_log m
    norm_num at H
    linarith
  obtain ⟨hl,hu⟩ := collision_harmonic_error w p hw hp
  have eL := mul_le_mul_of_nonneg_left hL (show 0≤(w:ℝ)^2/4 by positivity)
  have eU := mul_le_mul_of_nonneg_left hU (show 0≤(w:ℝ)^2/4 by positivity)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (w:ℝ)]

theorem internal_energy_two_parity_log_error (w : ℕ) (hw : 2 ≤ w) :
    |(internalEnergy w 0 : ℝ) + internalEnergy w 1 - (w:ℝ)^2/4 * Real.log w| ≤
      5/2*(w:ℝ)^2 := by
  have h₀ := internal_energy_log_error w 0 hw (by decide)
  have h₁ := internal_energy_log_error w 1 hw (by decide)
  rw [abs_le] at h₀ h₁ ⊢
  constructor <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2]

end ErdosT3
