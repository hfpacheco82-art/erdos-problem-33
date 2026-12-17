import ErdosQuantitativeRate

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def ownerRadicand (s : ℝ) (k i j t : ℕ) : ℕ :=
  t^2+SquareResidual.b s k+i-SquareResidual.b s j

noncomputable def ownerOldHits (s : ℝ) (k i j : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (naturalSamples (s^k) a b).filter (fun t =>
    ∃ u : ℕ, u^2 ≤ ownerRadicand s k i j t ∧
      ownerRadicand s k i j t-u^2 < SquareResidual.w s j)

noncomputable def ownerDeepTail (s : ℝ) (k i J : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (k-2*J+1)).biUnion fun j => ownerOldHits s k i j a b

private theorem owner_b_mono (s : ℝ) (hs : 1 < s) : Monotone (SquareResidual.b s) := by
  intro i j h
  apply Nat.floor_mono
  have H := pow_le_pow_right₀ hs.le h
  gcongr

theorem physical_owner_tail_arc_bound (s : ℝ) (hs : 4/3 ≤ s) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ e : ℕ → ℝ, (∀ k, 0 ≤ e k) ∧ Tendsto (fun k : ℕ => (k:ℝ)*e k) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ i < SquareResidual.w s k, ∀ j : ℕ, j+2 ≤ k →
      ((ownerOldHits s k i j a b).card:ℝ)/s^k ≤
        ((b-a+1)/a)*((SquareResidual.w s j:ℝ)/s^k)+e k := by
  classical
  have hs' : 1 < s := by linarith
  let c₀ := pastOffset s 0/2
  have hc : 0 < c₀ := half_pos (past_offset_positive s hs' 0)
  obtain ⟨e,he,hE,HE⟩ := square_root_natural_arc_rate s c₀ 2 hs' hc ha.le hab
  refine ⟨e,he,hE,?_⟩
  let W := 2*SquareResidual.coef s+4
  have hW : 0 < W := by dsimp [W]; linarith [SquareResidual.coef_pos s hs]
  have Hlim := (SquareResidual.invscale s hs).const_mul W
  rw [mul_zero] at Hlim
  have HHlim := (SquareResidual.invscale s hs).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at HHlim
  filter_upwards [(tendsto_order.mp Hlim).2 1 zero_lt_one,(tendsto_order.mp HHlim).2 c₀ hc] with k hUpper hLower i hi j hj
  let R := s^k
  let D := (SquareResidual.b s k:ℝ)+i-SquareResidual.b s j
  have hR : 0 < R := pow_pos (by linarith) _
  have hR₁ : 1 ≤ R := one_le_pow₀ hs'.le
  have hr₂ : 0 < R^2 := sq_pos_of_pos hR
  have hb₀ : SquareResidual.b s j ≤ SquareResidual.b s k := owner_b_mono s hs' (by omega)
  have HD0 : 0 ≤ D := by
    have H₀ : (SquareResidual.b s j:ℝ) ≤ SquareResidual.b s k := by exact_mod_cast hb₀
    dsimp [D]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hD₁ : D/R^2 ≤ 2 := by
    have Hi : (i:ℝ) ≤ SquareResidual.w s k := by exact_mod_cast hi.le
    have Hw := (abs_le.mp (SquareResidual.width_error s hs k)).2
    have HW : (SquareResidual.w s k:ℝ) ≤ W*R := by
      unfold W
      linarith only [Hw,hR₁,show (2*SquareResidual.coef s+4)*R=2*SquareResidual.coef s*s^k+4*R by dsimp [R]; ring]
    have Hp : W < R := by
      have H : W/R < 1 := by simpa only [mul_one_div] using hUpper
      simpa only [one_mul] using (div_lt_iff₀ hR).mp H
    apply (div_le_iff₀ hr₂).mpr
    have HB := SquareResidual.low_b s k
    change (SquareResidual.b s k:ℝ) ≤ R^2 at HB
    have HP := mul_le_mul_of_nonneg_right Hp.le hR.le
    dsimp [D]
    linarith only [Hi,HW,HB,HP,Nat.cast_nonneg (α:=ℝ) (SquareResidual.b s j),
      show R*R=R^2 from (pow_two _).symm]
  have hD₀ : c₀ ≤ D/R^2 := by
    have He : (s^j)^2 * (s^2)^2 ≤ R^2 := by
      rw [← mul_pow,← pow_add]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hs'.le hj) 2
    have H₂ : 0 < (s^2)^2 := by positivity
    have H₀ : (SquareResidual.b s j:ℝ) ≤ R^2*((s^2)⁻¹)^2 := by
      rw [inv_pow, ← div_eq_mul_inv]
      exact (SquareResidual.low_b s j).trans ((le_div_iff₀ H₂).2 He)
    have H₁ : R^2 < (SquareResidual.b s k:ℝ)+1 := SquareResidual.high_b s k
    have HH : 1 < c₀*R^2 := by
      have H : (1:ℝ)/R^2 < c₀ := by simpa only [div_pow,one_pow] using hLower
      exact (div_lt_iff₀ hr₂).mp H
    have HH₀ : 2*c₀*R^2 = R^2-R^2*((s^2)⁻¹)^2 := by
      dsimp [c₀,pastOffset]
      ring
    apply (le_div_iff₀ hr₂).2
    dsimp [D]
    linarith only [H₀,H₁,HH,HH₀,Nat.cast_nonneg (α:=ℝ) i]
  let p := (SquareResidual.w s j:ℝ)/(a*R)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  let S := naturalSamples R a b
  let T := S.filter (fun t : ℕ => Int.fract (Real.sqrt ((t:ℝ)^2+D)) < p)
  have Hsub : ownerOldHits s k i j a b ⊆ T := by
    intro t ht
    obtain ⟨hS,u,hu,hu'⟩ : t ∈ S ∧ ∃ u, u^2 ≤ ownerRadicand s k i j t ∧
        ownerRadicand s k i j t-u^2 < SquareResidual.w s j := by
      simpa only [ownerOldHits,Finset.mem_filter] using ht
    let Z := ownerRadicand s k i j t
    have hZ : (Z:ℝ)=(t:ℝ)^2+D := by
      unfold Z ownerRadicand
      rw [Nat.cast_sub (hb₀.trans (by omega : SquareResidual.b s k≤t^2+SquareResidual.b s k+i))]
      push_cast
      dsimp [D]; ring
    have ht' := (natural_sample_membership hR t).mp hS
    have ht₀ := (le_div_iff₀ hR).mp ht'.1
    have ht₁ : 0 < (t:ℝ) := (mul_pos ha hR).trans_le ht₀
    have hZ₀ : 0 < Z := by
      have HH : 0 < (Z:ℝ) := by rw [hZ]; positivity
      exact_mod_cast HH
    have HV := (sqrt_ramp_threshold Z (SquareResidual.w s j) hZ₀).1 ⟨u,hu,hu'⟩
    rw [← sqrt_nat_fract] at HV
    refine mem_filter.mpr ⟨hS,?_⟩
    rw [← hZ]
    apply HV.trans_le
    have hSrt : (t:ℝ) ≤ Real.sqrt Z := by
      have H := Real.sqrt_le_sqrt (show (t:ℝ)^2 ≤ (Z:ℝ) by rw [hZ]; linarith)
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at H
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos ha hR)
      (ht₀.trans (hSrt.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have Hcount : ((ownerOldHits s k i j a b).card:ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card Hsub
  have Hrate := HE k D p ⟨hD₀,hD₁⟩ hp
  have Hmass := natural_samples_mass_error R a b hR ha.le hab.le
  have hInv : 1/R ≤ 1 := (div_le_one hR).2 hR₁
  have Hn : (S.card:ℝ)/R ≤ b-a+1 := by
    linarith [(abs_le.mp Hmass).2]
  change ((ownerOldHits s k i j a b).card:ℝ)/R ≤ ((b-a+1)/a)*((SquareResidual.w s j:ℝ)/R)+e k
  apply (div_le_div_of_nonneg_right Hcount hR.le).trans (Hrate.trans _)
  have H := mul_le_mul_of_nonneg_left Hn hp
  refine (add_le_add_right H _).trans_eq ?_
  dsimp [p]
  field_simp [ha.ne',hR.ne']
  <;> ring

theorem owner_deep_tail_uniform (s : ℝ) (hs : 4/3 ≤ s) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∃ E : ℕ → ℝ, (∀ k, 0 ≤ E k) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ J ≥ 1, ∀ᶠ k : ℕ in atTop, ∀ i < SquareResidual.w s k,
        ((ownerDeepTail s k i J a b).card:ℝ)/s^k ≤ C*(s^(2*J))⁻¹+E k := by
  have hs' : 1 < s := by linarith
  obtain ⟨e,he,hE,HE⟩ := physical_owner_tail_arc_bound s hs ha hab
  let K := (b-a+1)/a
  let M := 2*SquareResidual.constant s+1
  let E := fun k : ℕ => ((k:ℝ)+1)*e k
  have hK : 0 < K := div_pos (by linarith) ha
  have hM : 0 < M := by
    have Hcoef := SquareResidual.coef_pos s hs
    have hden : 0 < s-1 := by linarith
    dsimp [M,SquareResidual.constant]
    positivity
  refine ⟨K*M,mul_pos hK hM,E,fun k => mul_nonneg (by positivity) (he k),?_,?_⟩
  · have H := hE.const_mul (2:ℝ)
    rw [mul_zero] at H
    apply squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (by positivity) (he k)) _ H
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    calc
      _ ≤ (2*(k:ℝ))*e k := mul_le_mul_of_nonneg_right (by linarith) (he k)
      _ = _ := by ring
  · intro J hJ
    have Hlim := (SquareResidual.sumw_scale s hs).comp (tendsto_sub_atTop_nat (2*J))
    have HB := (tendsto_order.mp Hlim).2 M (by dsimp [M]; linarith)
    filter_upwards [HE,HB,eventually_ge_atTop (2*J)] with k hk hB hJk i hi
    let n := k-2*J
    have hR : 0 < s^k := pow_pos (by linarith) _
    have Hcard :=
      (Finset.card_biUnion_le (s:=range (n+1)) (t:=fun j => ownerOldHits s k i j a b))
    have HC : ((ownerDeepTail s k i J a b).card:ℝ) ≤
        ∑ j ∈ range (n+1), ((ownerOldHits s k i j a b).card:ℝ) := by
      exact_mod_cast Hcard
    have HS := div_le_div_of_nonneg_right HC hR.le
    have Hsum := sum_le_sum (s:=range (n+1)) (fun j hj => hk i hi j
      (by have := mem_range.mp hj; dsimp [n] at this; omega))
    rw [sum_add_distrib,Finset.sum_const, nsmul_eq_mul,card_range,← mul_sum,← Finset.sum_div,← Finset.sum_div] at Hsum
    have Hs : ∑ j ∈ range (n+1), (SquareResidual.w s j:ℝ) = SquareResidual.sumw s n := rfl
    rw [Hs] at Hsum
    have Hrate := HS.trans Hsum
    have Hpow : s^k=s^n*s^(2*J) := by rw [← pow_add,Nat.sub_add_cancel hJk]
    have HE₀ : SquareResidual.sumw s n/s^k =
        (SquareResidual.sumw s n/s^n)*(s^(2*J))⁻¹ := by rw [Hpow,div_eq_mul_inv, mul_inv]; ring
    rw [HE₀] at Hrate
    have Hmain := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hB.le (by positivity : 0≤(s^(2*J))⁻¹)) hK.le
    have Herr := mul_le_mul_of_nonneg_right (show ((n+1:ℕ):ℝ)≤(k:ℝ)+1 by
      exact_mod_cast (show n+1≤k+1 by dsimp [n]; omega)) (he k)
    refine Hrate.trans ((add_le_add Hmain Herr).trans_eq ?_)
    dsimp [E]
    ring

end ErdosT3
