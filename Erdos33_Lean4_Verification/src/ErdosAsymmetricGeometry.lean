import ErdosWeightedBlocks

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def interRad (q t : ℝ) (k : ℕ) : ℝ :=
  (if k%2=0 then 1 else t)*q^(k/2)

noncomputable def interBase (q t : ℝ) (k : ℕ) : ℕ := ⌊(interRad q t k)^2⌋₊
noncomputable def interRoot (q t : ℝ) (k : ℕ) : ℕ :=
  ⌈Real.sqrt (interBase q t (k+2)-interBase q t k : ℕ)⌉₊
noncomputable def interWidth (q t : ℝ) (k : ℕ) : ℕ := 2*interRoot q t k
noncomputable def interLo (q t : ℝ) (k : ℕ) : ℕ := 4*interBase q t k+2*(k%2)
noncomputable def interHi (q t : ℝ) (k : ℕ) : ℕ := interLo q t k+4*(interWidth q t k-1)
noncomputable def interBlock (q t : ℝ) (k : ℕ) : Finset ℕ :=
  (range (interWidth q t k)).image (fun j => interLo q t k+4*j)

theorem inter_rad_even (q t : ℝ) (n : ℕ) : interRad q t (2*n) = q^n := by
  simp [interRad,show (2*n)%2=0 by omega,show (2*n)/2=n by omega]
theorem inter_rad_odd (q t : ℝ) (n : ℕ) : interRad q t (2*n+1) = t*q^n := by
  simp [interRad,show (2*n+1)%2=1 by omega,show (2*n+1)/2=n by omega]
theorem inter_rad_step (q t : ℝ) (k : ℕ) : interRad q t (k+2) = q*interRad q t k := by
  unfold interRad
  rw [show (k+2)%2=k%2 by omega,show (k+2)/2=k/2+1 by omega,pow_succ]
  ring

theorem inter_rad_nonneg (q t : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ interRad q t k := by
  unfold interRad
  split_ifs <;> positivity

theorem inter_base_step_mono (q t : ℝ) (hq : 1 < q) (ht : 0 ≤ t) (k : ℕ) :
    interBase q t k ≤ interBase q t (k+2) := by
  unfold interBase
  rw [inter_rad_step]
  apply Nat.floor_mono
  have H := inter_rad_nonneg q t (show 0 ≤ q by linarith) ht k
  gcongr
  nlinarith [mul_nonneg (show 0 ≤ q-1 by linarith) H]

theorem inter_width_error (q t : ℝ) (hq : 1 < q) (ht : 0 ≤ t) (k : ℕ) :
    |(interWidth q t k:ℝ)-2*Real.sqrt (q^2-1)*interRad q t k| ≤ 4 := by
  let x := interRad q t k
  let y := Real.sqrt (q^2-1)*x
  let d := interBase q t (k+2)-interBase q t k
  let r := Real.sqrt (d:ℝ)
  have hq₀ : 0 ≤ q := by linarith
  have hx : 0 ≤ x := inter_rad_nonneg q t hq₀ ht k
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hq2 : 0 ≤ q^2-1 := by nlinarith
  have hy2 : y^2=x^2*(q^2-1) := by
    dsimp [y]
    rw [mul_pow,Real.sq_sqrt hq2]
    ring
  have hr2 : r^2=(d:ℝ) := Real.sq_sqrt (by positivity)
  have hD : (d:ℝ) = (interBase q t (k+2):ℝ)-interBase q t k :=
    Nat.cast_sub (inter_base_step_mono q t hq ht k)
  have hQ : (interRad q t (k+2))^2 = x^2*q^2 := by rw [inter_rad_step]; simp [x,mul_pow,mul_comm]
  have h₀ : (interBase q t k:ℝ) ≤ x^2 := Nat.floor_le (sq_nonneg _)
  have h₁ : x^2 < (interBase q t k:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : (interBase q t (k+2):ℝ) ≤ (interRad q t (k+2))^2 := Nat.floor_le (sq_nonneg _)
  have h₃ : (interRad q t (k+2))^2 < (interBase q t (k+2):ℝ)+1 := Nat.lt_floor_add_one _
  rw [hQ] at h₂ h₃
  have hd : |r^2-y^2|≤ 1 := by
    rw [hr2,hD,hy2]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hR : |r-y|≤ 1 := by
    obtain ⟨hL,hU⟩ := abs_le.mp hd
    apply abs_le.mpr
    constructor
    · by_contra! h
      have m := mul_pos (show 0 < y-r-1 by linarith) (show 0 < y+r by linarith)
      nlinarith only [m,hL,hr,h]
    · by_contra! h
      have m := mul_pos (show 0 < r-y-1 by linarith) (show 0 < y+r by linarith)
      nlinarith only [m,hU,hy,h]
  have TL : r≤(interRoot q t k:ℝ) := Nat.le_ceil _
  have TU : (interRoot q t k:ℝ)<r+1 := Nat.ceil_lt_add_one hr
  obtain ⟨L,U⟩:=abs_le.mp hR
  unfold interWidth
  push_cast
  change _ ≤ (4:ℝ)
  have HE : 2*Real.sqrt (q^2-1)*interRad q t k=2*y := by dsimp [y,x]; ring
  rw [HE]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem inter_lo_error (q t : ℝ) (k : ℕ) :
    |(interLo q t k:ℝ)-4*(interRad q t k)^2| ≤ 4 := by
  have hp : (k%2:ℕ)≤ 1 := by omega
  have H : ((k%2:ℕ):ℝ)≤ 1 := by exact_mod_cast hp
  have L : (interBase q t k:ℝ) ≤ (interRad q t k)^2 := Nat.floor_le (sq_nonneg _)
  have U : (interRad q t k)^2 < (interBase q t k:ℝ)+1 := Nat.lt_floor_add_one _
  unfold interLo
  push_cast
  exact abs_le.mpr ⟨by linarith [show (0:ℝ)≤(k%2:ℕ) by positivity],by linarith⟩

theorem inter_hi_error (q t : ℝ) (hq : 1 < q) (ht : 0≤ t) (k : ℕ) :
    |(interHi q t k:ℝ)-4*(interRad q t k)^2| ≤
      20+8*Real.sqrt (q^2-1)*interRad q t k := by
  obtain ⟨L,U⟩ := abs_le.mp (inter_lo_error q t k)
  have H₀ := (abs_le.mp (inter_width_error q t hq ht k)).2
  have H₁ : (interHi q t k:ℝ) ≤ (interLo q t k:ℝ)+4*interWidth q t k := by
    exact_mod_cast (show interHi q t k ≤ interLo q t k+4*interWidth q t k by unfold interHi; omega)
  have H₂ : (interLo q t k:ℝ) ≤ interHi q t k := by
    exact_mod_cast (show interLo q t k ≤ interHi q t k by unfold interHi; omega)
  have hR := inter_rad_nonneg q t (by linarith) ht k
  exact abs_le.mpr ⟨by linarith [mul_nonneg (Real.sqrt_nonneg (q^2-1)) hR],
    by linarith⟩

theorem inter_block_bounds (q t : ℝ) (k n : ℕ) (h : n ∈ interBlock q t k) :
    interLo q t k ≤ n ∧ n ≤ interHi q t k := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  have I := Finset.mem_range.mp hi
  unfold interHi
  omega

theorem inter_block_card (q t : ℝ) (k : ℕ) : (interBlock q t k).card=interWidth q t k := by
  unfold interBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    change interLo q t k+4*a=interLo q t k+4*b at h
    omega

end ErdosT3
