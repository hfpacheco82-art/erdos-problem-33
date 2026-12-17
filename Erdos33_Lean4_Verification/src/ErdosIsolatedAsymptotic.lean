import ErdosAsymptoticBridge

namespace ErdosT3

open Filter Set Finset
open scoped Topology

theorem sqrt_tends_infty : Tendsto Real.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^2 : ℝ)] with x hx
  exact Real.le_sqrt_of_sq_le hx

/-- E02, isolated discontinuous blocks. The hypotheses allow arbitrary
    finite sets inside a sublinear interval; no consecutivity is needed.
    The conclusion encodes liminf at least 2 by all strict eventual bounds. -/
theorem isolated_discontinuous_liminf (A : ℕ → Finset ℕ) (U : ℕ → ℕ)
    (hU : ∀ᶠ n in atTop, ∀ a ∈ A n, a≤U n)
    (hsub : Tendsto (fun n => (U n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hcov : ∀ᶠ n in atTop, ∀ x<n, ∃ a∈A n, ∃ t : ℕ, x=a+t^2) :
    ∀ c : ℝ, c<2 → ∀ᶠ n in atTop, c < (A n).card/Real.sqrt (n:ℝ) := by
  let G := fun n : ℕ => Real.sqrt (n:ℝ)
  let J := fun n : ℕ => Real.sqrt (G n)
  let H := fun n : ℕ => ⌈G n * J n⌉₊
  let L := fun n : ℕ => n-H n
  let R := fun n : ℕ => Nat.sqrt (L n-U n)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg := sqrt_tends_infty.comp hn
  have hj := sqrt_tends_infty.comp hg
  have gi := tendsto_inv_atTop_zero.comp hg
  have ji := tendsto_inv_atTop_zero.comp hj
  have ni := tendsto_inv_atTop_zero.comp hn
  have hp : ∀ᶠ n : ℕ in atTop, 0<(n:ℝ) ∧ 0<G n ∧ 0<J n := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn'
    have h₁ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have h₂ : 0<G n := Real.sqrt_pos.2 h₁
    exact ⟨h₁,h₂,Real.sqrt_pos.2 h₂⟩
  have sqG (n : ℕ) : (G n)^2 = n := Real.sq_sqrt (by positivity)
  have sqJ (n : ℕ) : (J n)^2 = G n := Real.sq_sqrt (by exact Real.sqrt_nonneg _)
  have hH : Tendsto (fun n => (H n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => by positivity) _ (by simpa using ji.add ni)
    filter_upwards [hp] with n hn'
    obtain ⟨hnp,hgp,hjp⟩ := hn'
    have H' : (H n:ℝ) ≤ G n * J n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have H'' : (G n * J n + 1)/(n:ℝ) = (J n)⁻¹ + (n:ℝ)⁻¹ := by
      field_simp [ne_of_gt hnp,ne_of_gt hjp]
      nlinarith only [sqG n, congrArg (fun x => G n*x) (sqJ n)]
    exact (div_le_div_of_nonneg_right H' hnp.le).trans_eq H''
  have hLU : ∀ᶠ n in atTop, H n + U n ≤ n := by
    have z : ((0:ℝ)+0)<1 := by norm_num
    filter_upwards [hp,(hH.add hsub).eventually (Iio_mem_nhds z)] with n hn' ht
    have hh : ((H n:ℝ)+(U n:ℝ))/(n:ℝ) < 1 := by
      rw [add_div]
      exact ht
    have hcast : ((H n:ℝ)+(U n:ℝ)) ≤ n := by
      have := (div_lt_iff₀ hn'.1).mp hh
      linarith
    exact_mod_cast hcast
  let G' := fun n : ℕ => Real.sqrt ((L n-U n : ℕ):ℝ)
  have hscaled : Tendsto (fun n => ((L n-U n : ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have z := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hH).sub hsub
    apply (show Tendsto (fun n => (1:ℝ)-(H n:ℝ)/(n:ℝ)-(U n:ℝ)/(n:ℝ)) atTop (𝓝 1) by simpa using z).congr'
    filter_upwards [hp,hLU] with n hn' hh
    have e1 : H n ≤ n := by omega
    have e2 : U n ≤ L n := by dsimp [L]; omega
    have hne : (n:ℝ)≠0 := ne_of_gt hn'.1
    dsimp [L] at e2 ⊢
    rw [Nat.cast_sub e2,Nat.cast_sub e1]
    field_simp [hne]
  have hg' : Tendsto (fun n => G' n/G n) atTop (𝓝 1) := by
    have H' := Real.continuous_sqrt.continuousAt.tendsto.comp hscaled
    rw [Real.sqrt_one] at H'
    apply H'.congr
    intro n
    exact Real.sqrt_div (show (0:ℝ) ≤ ((L n-U n:ℕ):ℝ) by positivity) _
  have gap : Tendsto (fun n => (G' n-(R n:ℝ))/G n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ gi
    · exact .of_forall fun n => div_nonneg (sub_nonneg.mpr Real.nat_sqrt_le_real_sqrt) (Real.sqrt_nonneg _)
    · exact .of_forall fun n => by
        have h := Real.real_sqrt_le_nat_sqrt_succ (a := L n-U n)
        change _ ≤ (G n)⁻¹
        rw [← one_div]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        change Real.sqrt ((L n-U n:ℕ):ℝ) - (Nat.sqrt (L n-U n):ℝ) ≤ 1
        linarith
  have hrG : Tendsto (fun n => (R n:ℝ)/G n) atTop (𝓝 1) := by
    convert hg'.sub gap using 1
    · ext n
      simp only [← sub_div]
      congr 1
      ring
    · norm_num
  have hRH : Tendsto (fun n => (R n:ℝ)/(H n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => by positivity) _ ji
    filter_upwards [hp] with n hn'
    obtain ⟨hnp,hgp,hjp⟩ := hn'
    have rG : (R n:ℝ) ≤ G n := Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (by
      exact_mod_cast (show L n-U n≤n by dsimp [L]; omega)))
    have hh : G n * J n ≤ H n := Nat.le_ceil _
    have Hpos : 0 < (H n:ℝ) := (mul_pos hgp hjp).trans_le hh
    change _ ≤ (J n)⁻¹
    rw [← one_div]
    exact (div_le_div_of_nonneg_right rG Hpos.le).trans (by
      apply (div_le_div_iff₀ Hpos hjp).2
      simpa only [one_mul] using hh)
  have hHR : ∀ᶠ n in atTop, 0<H n ∧ 0<R n := by
    filter_upwards [hp,hrG.eventually (Ioi_mem_nhds (show (1:ℝ)/2<1 by norm_num))] with n hn' rr
    have hh : 0<(H n:ℝ) := (mul_pos hn'.2.1 hn'.2.2).trans_le (Nat.le_ceil _)
    have hr : 0<(R n:ℝ) := by
      have hh' : 0<(R n:ℝ)/G n := by linarith
      simpa only [zero_mul] using (lt_div_iff₀ hn'.2.1).mp hh'
    exact ⟨by exact_mod_cast hh,by exact_mod_cast hr⟩
  apply isolated_window_transfer A L H R U G (hp.mono fun _ h => h.2.1) hHR hU _ _ hrG hRH
  · filter_upwards [hLU] with n h
    have hb := Nat.sqrt_le' (L n-U n)
    change (R n)^2≤L n-U n at hb
    dsimp [L] at h hb ⊢
    omega
  · filter_upwards [hLU,hcov] with n h hc x hx
    apply hc x
    have e := (mem_Ico.mp hx).2
    dsimp [L] at e
    omega

#print axioms isolated_discontinuous_liminf
end ErdosT3
