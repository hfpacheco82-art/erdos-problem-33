import ErdosFourierGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem separated_mesh_span (f : ℕ → ℝ) (N : ℕ) (lam : ℝ)
    (hstep : ∀ i < N, lam ≤ f (i+1)-f i) :
    ∀ n ≤ N, ∀ m ≤ n, ((n:ℝ)-(m:ℝ))*lam ≤ f n-f m := by
  intro n
  induction n with
  | zero =>
    intro hn m hm
    have H : m = 0 := by omega
    simp [H]
  | succ n ih =>
    intro hn m hm
    by_cases H : m = n+1
    · simp [H]
    · have hmn : m ≤ n := by omega
      have K := ih (by omega) m hmn
      have H' := hstep n (by omega)
      push_cast
      linarith only [K,H']

theorem separated_mesh_slice_card (f : ℕ → ℝ) (N : ℕ) (lam a b : ℝ)
    (hlam : 0 < lam) (hab : a ≤ b) (hstep : ∀ i < N, lam ≤ f (i+1)-f i) :
    ((meshSlice N f a b).card:ℝ)*lam ≤ b-a+lam := by
  let S := meshSlice N f a b
  by_cases H : S.Nonempty
  · let l := S.min' H
    let r := S.max' H
    have hl := mem_meshSlice.mp (S.min'_mem H)
    have hr := mem_meshSlice.mp (S.max'_mem H)
    have hlr : l ≤ r := S.min'_le _ (S.max'_mem H)
    have HC : S.card ≤ r+1-l := by
      rw [← Nat.card_Icc]
      exact Finset.card_le_card fun i hi => Finset.mem_Icc.mpr
        ⟨S.min'_le _ hi, S.le_max' _ hi⟩
    have HC' : (S.card:ℝ) ≤ ((r+1-l:ℕ):ℝ) := by exact_mod_cast HC
    have HS := separated_mesh_span f N lam hstep r hr.1.le l hlr
    change (S.card:ℝ)*lam ≤ _
    apply (mul_le_mul_of_nonneg_right HC' hlam.le).trans
    rw [Nat.cast_sub (by omega : l ≤ r+1),Nat.cast_add,Nat.cast_one]
    linarith only [HS,hl.2.1,hr.2.2,show ((r:ℝ)+1-(l:ℝ))*lam=((r:ℝ)-(l:ℝ))*lam+lam by ring]
  · have HE := Finset.not_nonempty_iff_eq_empty.mp H
    change (S.card:ℝ)*lam ≤ _
    simp [HE]
    linarith

theorem separated_mesh_resonant_count (f : ℕ → ℝ) (N : ℕ) (lam ρ : ℝ)
    (hlam : 0 < lam) (hρ : 0 ≤ ρ) (hstep : ∀ i < N, lam ≤ f (i+1)-f i)
    (Z : Finset ℤ) :
    ((Z.biUnion fun z => meshSlice N f ((z:ℝ)-ρ) ((z:ℝ)+ρ)).card:ℝ)*lam ≤
      (Z.card:ℝ)*(2*ρ+lam) := by
  classical
  have H : ((Z.biUnion fun z => meshSlice N f ((z:ℝ)-ρ) ((z:ℝ)+ρ)).card:ℝ) ≤
      ∑ z ∈ Z, ((meshSlice N f ((z:ℝ)-ρ) ((z:ℝ)+ρ)).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s:=Z) (t:=fun z => meshSlice N f ((z:ℝ)-ρ) ((z:ℝ)+ρ)))
  apply (mul_le_mul_of_nonneg_right H hlam.le).trans
  have E : (∑ _z ∈ Z, (2*ρ+lam)) = (Z.card:ℝ)*(2*ρ+lam) := by simp only [sum_const,nsmul_eq_mul]
  rw [Finset.sum_mul,← E]
  apply Finset.sum_le_sum
  intro z hz
  have HH := separated_mesh_slice_card f N lam ((z:ℝ)-ρ) ((z:ℝ)+ρ) hlam (by linarith) hstep
  linarith only [HH]


theorem one_shift_curvature_uniform (c₀ c₁ B : ℝ)
    (hc : 0 < c₀) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ U > 0, ∀ c ∈ Set.Icc c₀ c₁, ∀ x ∈ Set.Icc (0:ℝ) B,
      L ≤ candidateJet2 0 c x ∧ candidateJet2 0 c x ≤ U := by
  by_cases H : c₀ ≤ c₁
  · have hc₁ : 0 < c₁ := hc.trans_le H
    let L := c₀ / (Real.sqrt (B^2+c₁))^3
    let U := c₁ / (Real.sqrt c₀)^3
    have hL : 0 < L := div_pos hc (pow_pos (Real.sqrt_pos.mpr (by linarith [sq_nonneg B])) _)
    have hU : 0 < U := div_pos hc₁ (pow_pos (Real.sqrt_pos.mpr hc) _)
    refine ⟨L,hL,U,hU,?_⟩
    intro c hC x hx
    have hc' : 0 < c := hc.trans_le hC.1
    have hD : 0 < Real.sqrt (x^2+c) := Real.sqrt_pos.mpr (by linarith [sq_nonneg x])
    have hdlo : (Real.sqrt c₀)^3 ≤ (Real.sqrt (x^2+c))^3 := by
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith [sq_nonneg x,hC.1])) _
    have hdhi : (Real.sqrt (x^2+c))^3 ≤ (Real.sqrt (B^2+c₁))^3 := by
      have hh := pow_le_pow_left₀ hx.1 hx.2 2
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith [hC.2])) _
    have E : candidateJet2 0 c x = c/(Real.sqrt (x^2+c))^3 := by
      unfold candidateJet2 candidateRadicand
      simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,sub_zero]
      field_simp [hD.ne']
      ring
    rw [E]
    exact ⟨(div_le_div_of_nonneg_left hc.le (pow_pos hD _) hdhi).trans
      (div_le_div_of_nonneg_right hC.1 (by positivity)),
      (div_le_div_of_nonneg_right hC.2 (by positivity)).trans
        (div_le_div_of_nonneg_left hc₁.le (pow_pos (Real.sqrt_pos.mpr hc) _) hdlo)⟩
  · exact ⟨1,zero_lt_one,1,zero_lt_one,fun _ h => (H (h.1.trans h.2)).elim⟩


theorem second_difference_mvt (f : ℝ → ℝ) (x h : ℝ) (hh : 0 < h)
    (hd : ∀ t ∈ Icc x (x+2*h), DifferentiableAt ℝ f t)
    (hdd : ∀ t ∈ Icc x (x+2*h), DifferentiableAt ℝ (deriv f) t) :
    ∃ ξ ∈ Ioo x (x+2*h),
      (f (x+2*h)-f (x+h)) - (f (x+h)-f x) = h^2*deriv (deriv f) ξ := by
  let g := fun t => f (t+h) - f t
  have H (t : ℝ) (ht : t ∈ Icc x (x+h)) :
      HasDerivAt g (deriv f (t+h)-deriv f t) t := by
    have H₁ : t+h ∈ Icc x (x+2*h) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have H₂ : t ∈ Icc x (x+2*h) := ⟨ht.1,by linarith [ht.2]⟩
    exact (((hd _ H₁).hasDerivAt.comp t ((hasDerivAt_id t).add_const h)).sub
      (hd _ H₂).hasDerivAt).congr_deriv (by simp)
  obtain ⟨y,hy,he⟩ := phase_mesh_increment_mvt g x h hh (fun t ht => (H t ht).differentiableAt)
  rw [(H y ⟨hy.1.le,hy.2.le⟩).deriv] at he
  obtain ⟨z,hz,hze⟩ := phase_mesh_increment_mvt (deriv f) y h hh
    (fun t ht => hdd t ⟨hy.1.le.trans ht.1,by linarith [hy.2,ht.2]⟩)
  refine ⟨z,⟨hy.1.trans hz.1,by linarith [hy.2,hz.2]⟩,?_⟩
  have A := (div_eq_iff hh.ne').mp he
  have B := (div_eq_iff hh.ne').mp hze
  dsimp [g] at A
  rw [show x+h+h=x+2*h by ring] at A
  rw [B] at A
  linear_combination A


theorem half_circle_phasor_gap (x : ℝ) (hx : |x| ≤ 1/2) :
    4*|x| ≤ ‖1-phasor (2*Real.pi*x)‖ := by
  let y := Real.pi*x
  have H := Complex.abs_im_le_norm (phasor (-y)-phasor y)
  have HE : (phasor (-y)-phasor y).im = -2*Real.sin y := by
    simp [phasor,Complex.exp_im,Complex.mul_re,Complex.mul_im,Real.sin_neg]
    ring
  have HN : ‖phasor (-y)-phasor y‖ = ‖1-phasor (2*Real.pi*x)‖ := by
    have H₀ : (-y)+(2*Real.pi*x)=y := by dsimp [y]; ring
    rw [show phasor (-y)-phasor y = phasor (-y)*(1-phasor (2*Real.pi*x)) by
      rw [mul_sub,mul_one,← phasor_add,H₀],norm_mul,phasor_norm,one_mul]
  have Hy : |y| = Real.pi*|x| := by dsimp [y]; rw [abs_mul,abs_of_pos Real.pi_pos]
  have HS := Real.mul_abs_le_abs_sin (x:=y) (by
    rw [Hy]
    linarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
  rw [HE,HN,abs_mul,show |(-2:ℝ)|=2 by norm_num] at H
  rw [Hy,show 2/Real.pi*(Real.pi*|x|)=2*|x| by field_simp [Real.pi_ne_zero]; ring] at HS
  linarith only [HS,H]

theorem integer_cell_phasor_gap (x ρ : ℝ) (z : ℤ)
    (hρ : 0 ≤ ρ) (hL : (z:ℝ)+ρ ≤ x) (hU : x ≤ (z:ℝ)+1-ρ) :
    4*ρ ≤ ‖1-phasor (2*Real.pi*x)‖ := by
  have HE (j : ℤ) : phasor (2*Real.pi*(x-j)) = phasor (2*Real.pi*x) := by
    have H : phasor (2*Real.pi*(j:ℝ))=1 := (phasor_eq_one_iff_integer _).2 ⟨j,rfl⟩
    have H₁ : 2*Real.pi*(x-j)+2*Real.pi*(j:ℝ) = 2*Real.pi*x := by ring
    rw [← H₁,phasor_add,H,mul_one]
  by_cases H : x ≤ (z:ℝ)+1/2
  · have hh : 0 ≤ x-(z:ℝ) := by linarith
    have Hx : |x-(z:ℝ)| ≤ 1/2 := by rw [abs_of_nonneg hh]; linarith
    have Q := half_circle_phasor_gap _ Hx
    rw [HE z,abs_of_nonneg hh] at Q
    linarith
  · have hh : x-((z+1:ℤ):ℝ) ≤ 0 := by push_cast; linarith
    have Hx : |x-((z+1:ℤ):ℝ)| ≤ 1/2 := by rw [abs_of_nonpos hh]; push_cast; linarith
    have Q := half_circle_phasor_gap _ Hx
    rw [HE (z+1),abs_of_nonpos hh] at Q
    push_cast at Q
    linarith

end ErdosT3
