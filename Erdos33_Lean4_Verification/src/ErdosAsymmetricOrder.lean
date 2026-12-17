import ErdosAsymmetricGeometry
import ErdosOrderedCore

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem inter_radius_infty (q t : ℝ) (hq : 1 < q) (ht : 1 < t) :
    Tendsto (interRad q t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨K,HK⟩ := eventually_atTop.mp (tendsto_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt hq) b)
  filter_upwards [eventually_ge_atTop (2*K)] with k hk
  have H := HK (k/2) (by omega)
  have he : k = 2*(k/2)+k%2 := by omega
  have hp : k%2=0 ∨ k%2=1 := by omega
  rcases hp with h|h
  · have hh : k=2*(k/2) := by omega
    rwa [← inter_rad_even q t,← hh] at H
  · have hh : k=2*(k/2)+1 := by omega
    have Hpos : 0 ≤ q^(k/2) := by positivity
    have H' : q^(k/2) ≤ t*q^(k/2) := by
      nlinarith only [mul_nonneg (show 0 ≤ t-1 by linarith) Hpos]
    have HH := H.trans H'
    rwa [← inter_rad_odd q t,← hh] at HH

theorem inter_lo_infty (q t : ℝ) (hq : 1 < q) (ht : 1 < t) :
    Tendsto (interLo q t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [tendsto_atTop.mp (inter_radius_infty q t hq ht) ((n:ℝ)+2)] with j hj
  have H := (abs_le.mp (inter_lo_error q t j)).1
  have HE : (n:ℝ) ≤ interLo q t j := by
    nlinarith only [H,hj,Nat.cast_nonneg (α:=ℝ) n,
      mul_nonneg (show 0 ≤ interRad q t j-1 by linarith)
        (show 0 ≤ interRad q t j by linarith)]
  exact_mod_cast HE

theorem inter_radius_next (q t : ℝ) (hq : 1 < q) (ht : 1 < t) (htq : t < q) (k : ℕ) :
    min t (q/t)*interRad q t k ≤ interRad q t (k+1) := by
  have hq₀ : 0 < q := by linarith
  have ht₀ : 0 < t := by linarith
  have hp : k%2=0 ∨ k%2=1 := by omega
  rcases hp with h|h
  · have hh : k=2*(k/2) := by omega
    have hh' : k+1=2*(k/2)+1 := by omega
    conv_lhs => rw [hh,inter_rad_even]
    rw [hh',inter_rad_odd]
    gcongr
    exact min_le_left _ _
  · have hh : k=2*(k/2)+1 := by omega
    have hh' : k+1=2*(k/2+1) := by omega
    conv_lhs => rw [hh,inter_rad_odd]
    rw [hh',inter_rad_even]
    calc
      _ ≤ (q/t)*(t*q^(k/2)) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp [ht₀.ne']; ring

theorem inter_separated (q t : ℝ) (hq : 1 < q) (ht : 1 < t) (htq : t < q) :
    ∀ᶠ k in atTop, interHi q t k < interLo q t (k+1) := by
  let ρ := min t (q/t)
  have hρ : 1 < ρ := lt_min ht ((lt_div_iff₀ (by linarith : 0 < t)).2 (by simpa using htq))
  let d := ρ^2-1
  have hd : 0 < d := by dsimp [d]; nlinarith
  let κ := Real.sqrt (q^2-1)
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  filter_upwards [tendsto_atTop.mp (inter_radius_infty q t hq ht) (max 1 ((2*κ+7)/d))] with k hk
  let x := interRad q t k
  let y := interRad q t (k+1)
  have hx : 1 ≤ x := (le_max_left ..).trans hk
  have hD : 2*κ+7 ≤ x*d :=
    (div_le_iff₀ hd).mp ((le_max_right ..).trans hk)
  have HM := mul_le_mul_of_nonneg_right hD (show 0 ≤ x by linarith)
  have HN : (ρ*x)^2 ≤ y^2 := by
    exact pow_le_pow_left₀ (by positivity) (inter_radius_next q t hq ht htq k) 2
  have HR : (ρ*x)^2 = x^2+x*d*x := by dsimp [d]; ring
  rw [HR] at HN
  have Hhi := (abs_le.mp (inter_hi_error q t hq (by linarith) k)).2
  have Hlo := (abs_le.mp (inter_lo_error q t (k+1))).1
  change (interHi q t k:ℝ)-4*x^2 ≤ 20+8*κ*x at Hhi
  change -4 ≤ (interLo q t (k+1):ℝ)-4*y^2 at Hlo
  exact_mod_cast (show (interHi q t k:ℝ) < interLo q t (k+1) by
    nlinarith only [Hlo,Hhi,HN,HM,hx])

noncomputable def interOrdered (q t : ℝ) (hq : 1 < q) (ht : 1 < t) (htq : t < q)
    (seed : Finset ℕ) : OrderedBlocks where
  B := interBlock q t
  lo := interLo q t
  hi := interHi q t
  seed := seed
  lo_le_hi := by intro k; unfold interHi; omega
  bounds := inter_block_bounds q t
  lo_infty := inter_lo_infty q t hq ht
  sep := inter_separated q t hq ht htq

end ErdosT3
