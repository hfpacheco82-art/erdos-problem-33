import ErdosAsymmetricGeometry
import ErdosSafeWidth

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem inter_base_phase_infty (q t : ℝ) (hq : 1 < q) (ht : 1 < t) (c : ℕ) (hc : c < 2) :
    Tendsto (fun j : ℕ => interBase q t (2*j+c)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  have H := tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) ((n:ℝ)+2)
  filter_upwards [H] with j hj
  have Hq : 0 ≤ q^j := by positivity
  have hC : q^j ≤ interRad q t (2*j+c) := by
    have hc' : c=0 ∨ c=1 := by omega
    rcases hc' with rfl|rfl
    · simpa only [add_zero,inter_rad_even] using (le_refl (q^j))
    · rw [inter_rad_odd]
      nlinarith only [mul_nonneg (show 0≤ t-1 by linarith) Hq]
  have hR : 0 ≤ interRad q t (2*j+c) := Hq.trans hC
  apply Nat.le_floor
  nlinarith only [hj,hC,Nat.cast_nonneg (α:=ℝ) n,
    mul_nonneg (show 0≤ interRad q t (2*j+c)-1 by linarith) hR]

theorem inter_base_locate (q t : ℝ) (hq : 1 < q) (ht : 1 < t) (c z : ℕ) (hc : c < 2)
    (hz : interBase q t c ≤ z) :
    ∃ k, k%2=c ∧ interBase q t k ≤ z ∧ z < interBase q t (k+2) := by
  have P : ∃ j, z < interBase q t (2*j+c) := by
    obtain ⟨j,hj⟩ := (tendsto_atTop.mp (inter_base_phase_infty q t hq ht c hc) (z+1)).exists
    exact ⟨j,by omega⟩
  let j := Nat.find P
  have hj : z < interBase q t (2*j+c) := Nat.find_spec P
  have hj₀ : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero,zero_add] at hj
    omega
  let k := 2*(j-1)+c
  have hk : k+2=2*j+c := by dsimp [k]; omega
  refine ⟨k,by dsimp [k]; omega,?_ ,by rwa [hk]⟩
  exact Nat.le_of_not_gt (Nat.find_min P (show j-1 < j by omega))

theorem inter_same_family_jump (q t : ℝ) (hq : 1 < q) (ht : 1 < t) (c : ℕ) (hc : c < 2) :
    ∀ᶠ j : ℕ in atTop, interBase q t (2*j+c) < interBase q t (2*j+c+2) := by
  let d := q^2-1
  have hd : 0 < d := by dsimp [d]; nlinarith
  have H0 := tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) (max 1 (1/d))
  filter_upwards [H0] with j hj
  let x := interRad q t (2*j+c)
  have Hx : q^j ≤ x := by
    have hc' : c=0 ∨ c=1 := by omega
    rcases hc' with rfl|rfl
    · simp [x,inter_rad_even]
    · dsimp [x]
      rw [inter_rad_odd]
      nlinarith only [mul_nonneg (show 0≤ t-1 by linarith) (show 0≤ q^j by positivity)]
  have hx : 1 ≤ x := (le_max_left ..).trans (hj.trans Hx)
  have HH : 1 ≤ x*d := (div_le_iff₀ hd).mp ((le_max_right ..).trans (hj.trans Hx))
  have HH' := mul_le_mul_of_nonneg_right HH (show 0 ≤ x by linarith)
  have HL : (interBase q t (2*j+c):ℝ) ≤ x^2 := Nat.floor_le (sq_nonneg _)
  have HK : (interBase q t (2*j+c)+1:ℕ) ≤ interBase q t (2*j+c+2) := by
    apply Nat.le_floor
    rw [inter_rad_step]
    change ((interBase q t (2*j+c)+1:ℕ):ℝ) ≤ (q*x)^2
    push_cast
    dsimp [d] at HH'
    nlinarith only [HL,HH',hx]
  omega

theorem inter_local_width (q t : ℝ) (k : ℕ) (h : interBase q t k < interBase q t (k+2)) :
    Both (interWidth q t k) (interBase q t (k+2)-interBase q t k+1) := by
  let d := interBase q t (k+2)-interBase q t k
  let T := interRoot q t k
  have hT : Real.sqrt (d:ℝ) ≤ (T:ℝ) := Nat.le_ceil _
  have HH := (Real.sqrt_le_iff.mp hT).2
  have Hd : d ≤ T*T := by exact_mod_cast (show (d:ℝ) ≤ (T:ℝ)*(T:ℝ) by simpa [pow_two] using HH)
  have hp : 0 < d := Nat.sub_pos_of_lt h
  have hT₀ : 0 < T := by
    by_cases H : T=0
    · simp [H] at Hd
      omega
    · omega
  change Both (2*T) (d+1)
  exact (both_even _ _).mpr (by omega)

/-- Actual coverage of the interleaved construction by positive squares, with
    no arithmetic condition on the two starting floors. -/
theorem inter_asymmetric_eventual_positive (q t : ℝ) (hq : 1 < q) (ht : 1 < t)
    (seed : Finset ℕ) :
    ∃ B : ℕ, ∀ n ≥ B, ∃ a v : ℕ, 0 < a ∧ 0 < v ∧
      (a ∈ seed ∨ ∃ k, a ∈ interBlock q t k) ∧ n=a+v^2 := by
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp (inter_same_family_jump q t hq ht 0 (by decide))
  obtain ⟨K₁,hK₁⟩ := eventually_atTop.mp (inter_same_family_jump q t hq ht 1 (by decide))
  let K := max K₀ K₁
  let M := max (interBase q t (2*(K+1))) (interBase q t (2*(K+1)+1))
  refine ⟨4*M,?_⟩
  intro n hn
  let z := n/4
  let c := n%4/2
  let p := n%4%2
  have hc : c < 2 := by dsimp [c]; omega
  have hp : p=0 ∨ p=1 := by dsimp [p]; omega
  have Hc (j : ℕ) : K ≤ j → interBase q t (2*j+c) < interBase q t (2*j+c+2) := by
    intro hj
    have H : c=0 ∨ c=1 := by omega
    rcases H with h|h
    · rw [h]; exact hK₀ j ((le_max_left ..).trans hj)
    · rw [h]; exact hK₁ j ((le_max_right ..).trans hj)
  have hM : M ≤ z := by dsimp [z]; omega
  have hq₀ : 0 < q := by linarith
  have ht₀ : 0 < t := by linarith
  have HB (k : ℕ) : 1 ≤ interBase q t k := by
    apply Nat.le_floor
    have H : 1 ≤ interRad q t k := by
      unfold interRad
      have hh : 1 ≤ q^(k/2) := one_le_pow₀ hq.le
      split_ifs
      · simpa
      · nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ q^(k/2) by positivity)]
    norm_num
    exact H.trans (le_abs_self _)
  have hU (j : ℕ) : Monotone (fun v => interBase q t (2*v+j)) := by
    apply monotone_nat_of_le_succ
    intro i
    simpa only [show 2*(i+1)+j=2*i+j+2 by omega] using inter_base_step_mono q t hq ht₀.le (2*i+j)
  have hbase : interBase q t (2*(K+1)+c) ≤ z := by
    have H : c=0 ∨ c=1 := by omega
    rcases H with h|h
    · simpa [h,M] using (le_max_left (interBase q t (2*(K+1))) (interBase q t (2*(K+1)+1))).trans hM
    · simpa only [h] using (le_max_right (interBase q t (2*(K+1))) (interBase q t (2*(K+1)+1))).trans hM
  have hz : interBase q t c ≤ z := by
    simpa using (hU c (Nat.zero_le (K+1))).trans hbase
  obtain ⟨k,hpar,hlo,hhi⟩ := inter_base_locate q t hq ht c z hc hz
  let j := k/2
  have hj : k=2*j+c := by dsimp [j]; omega
  have hK : K+1 ≤ j := by
    apply Nat.le_of_not_gt
    intro hbad
    have H := hU c (show j+1 ≤ K+1 by omega)
    change interBase q t (2*(j+1)+c) ≤ interBase q t (2*(K+1)+c) at H
    rw [hj,show 2*j+c+2=2*(j+1)+c by omega] at hhi
    omega
  have hk : interBase q t k < interBase q t (k+2) := by rw [hj]; exact Hc _ (by omega)
  have nsplit : n=4*z+2*c+p := by dsimp [z,c,p]; omega
  have pack (b t₀ i : ℕ) (hb : b%2=c) (hi : i < interWidth q t b)
      (ht : 0 < 2*t₀+p) (he : z=interBase q t b+t₀*(t₀+p)+i) :
      ∃ a v : ℕ, 0 < a ∧ 0 < v ∧
        (a ∈ seed ∨ ∃ k, a ∈ interBlock q t k) ∧ n=a+v^2 := by
    let a := interLo q t b+4*i
    have HA : a ∈ interBlock q t b := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
    have Hpos : 0 < a := by have H := HB b; dsimp [a,interLo]; omega
    refine ⟨a,2*t₀+p,Hpos,ht,Or.inr ⟨b,HA⟩,?_⟩
    have Et : (2*t₀+p)^2=4*(t₀*(t₀+p))+p := by
      rcases hp with h|h <;> rw [h] <;> ring
    rw [nsplit,he,Et]
    dsimp [a,interLo]
    rw [hb]
    omega
  rcases hp with hp|hp
  · by_cases H : interBase q t k < z
    · obtain ⟨u,i,hu,hi,hx⟩ := prefix_zero_positive _ _ _
        (inter_local_width q t k hk).1 (show 0 < z-interBase q t k by omega)
        (show z-interBase q t k < (interBase q t (k+2)-interBase q t k)+1 by omega)
      exact pack k u i hpar hi (by omega) (by rw [hp]; simp only [add_zero,← pow_two]; omega)
    · let b := 2*(j-1)+c
      have hbk : b+2=k := by dsimp [b]; omega
      have HJ : interBase q t b < interBase q t (b+2) := Hc (j-1) (by omega)
      obtain ⟨u,i,hu,hi,hx⟩ := prefix_zero_positive _ _ _
        (inter_local_width q t b HJ).1
        (show 0 < z-interBase q t b by rw [hbk] at HJ; omega)
        (show z-interBase q t b < (interBase q t (b+2)-interBase q t b)+1 by rw [hbk]; omega)
      exact pack b u i (by dsimp [b]; omega) hi (by omega)
        (by rw [hp]; simp only [add_zero,← pow_two]; rw [hbk] at HJ; omega)
  · obtain ⟨u,i,hi,hx⟩ := (inter_local_width q t k hk).2
      (z-interBase q t k) (by omega)
    exact pack k u i hpar hi (by omega) (by rw [hp]; omega)

end ErdosT3
