import ErdosQuantitativeArc
import ErdosOriginalFamily

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem nat_mul_inverse_shift_pow_zero (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ => (k:ℝ)*(((k:ℝ)+3)⁻¹)^n) atTop (𝓝 0) := by
  let v := fun k : ℕ => ((k:ℝ)+3)⁻¹
  have H := Filter.tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  have hv : Tendsto v atTop (𝓝 0) := tendsto_inv_atTop_zero.comp H
  have hlim : Tendsto (fun k : ℕ => (v k)^(n-1)) atTop (𝓝 0) := by
    simpa only [zero_pow (show n-1≠0 by omega)] using hv.pow (n-1)
  apply squeeze_zero' (Eventually.of_forall fun k => by positivity) _ hlim
  apply Eventually.of_forall
  intro k
  change (k:ℝ)*(v k)^n ≤ (v k)^(n-1)
  have Hv : 0 < (k:ℝ)+3 := by positivity
  have HC : (k:ℝ)*v k ≤ 1 := by
    change (k:ℝ)*((k:ℝ)+3)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    exact (div_le_one Hv).2 (by linarith)
  rw [show n=(n-1)+1 by omega, pow_succ]
  calc
    _ = ((k:ℝ)*v k)*(v k)^(n-1) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right HC (by dsimp [v] <;> positivity : 0≤(v k)^(n-1))

theorem nat_mul_shift_poly_div_exp_zero (s : ℝ) (hs : 1 < s) (n : ℕ) :
    Tendsto (fun k : ℕ => (k:ℝ)*((k:ℝ)+3)^n/s^k) atTop (𝓝 0) := by
  have h0 : 0 < s := by linarith
  have H := (tendsto_pow_const_div_const_pow_of_one_lt (n+1) hs).const_mul ((2:ℝ)^n)
  rw [mul_zero] at H
  apply squeeze_zero' (Eventually.of_forall fun k => by positivity) _ H
  filter_upwards [eventually_ge_atTop (3:ℕ)] with k hk
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have HE : ((k:ℝ)+3)^n ≤ (2*(k:ℝ))^n :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HE (by positivity)) (by positivity)).trans_eq
  rw [mul_pow,pow_succ]
  ring

/-- Uniform error on a positive mesh. The error remains negligible even
    after summing O(k) old blocks. The degree is polynomial in k, not R. -/
theorem square_root_arc_rate (s c₀ c₁ B : ℝ) (hs : 1 < s) (hc₀ : 0 < c₀) (hB : 0 ≤ B) :
    ∃ err : ℕ → ℝ, (∀ k, 0 ≤ err k) ∧ Tendsto (fun k : ℕ => (k:ℝ)*err k) atTop (𝓝 0) ∧
      ∀ (k : ℕ) (c x p : ℝ) (N : ℕ),
      c ∈ Set.Icc c₀ c₁ → 0 ≤ x → x+((N+1:ℕ):ℝ)/s^k ≤ B → 0 ≤ p → p ≤ 1 →
      ((range N).filter (fun j : ℕ => Int.fract (s^k*Real.sqrt ((x+(j:ℝ)/s^k)^2+c)) < p)).card/s^k ≤
        p*((N:ℝ)/s^k)+err k := by
  obtain ⟨K,hK,HK⟩ := square_root_arc_count_explicit c₀ c₁ B hc₀ hB
  have hs₀ : 0 < s := by linarith
  let v := fun k : ℕ => ((k:ℝ)+3)⁻¹
  let d := fun k : ℕ => (k:ℝ)+3
  let err := fun k : ℕ =>
    2*((2*(v k)^2+2*(v k)^8+(v k)^4/4)*B+5*(K*(v k)^8+K*(d k)^48/s^k))
  have hv (k : ℕ) : 0 < v k := by dsimp [v] <;> positivity
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  refine ⟨err,fun k => by dsimp [err]; positivity,?_,?_⟩
  · have H₂ := (nat_mul_inverse_shift_pow_zero 2 (by decide)).const_mul (2:ℝ)
    have H₈ := (nat_mul_inverse_shift_pow_zero 8 (by decide)).const_mul (2:ℝ)
    have H₄ := (nat_mul_inverse_shift_pow_zero 4 (by decide)).div_const (4:ℝ)
    have HK₈ := (nat_mul_inverse_shift_pow_zero 8 (by decide)).const_mul K
    have HK₄₈ := (nat_mul_shift_poly_div_exp_zero s hs 48).const_mul K
    have H := (((((H₂.add H₈).add H₄).mul_const B)).add
      ((HK₈.add HK₄₈).const_mul (5:ℝ))).const_mul (2:ℝ)
    simp only [mul_zero,zero_mul,zero_div,zero_add] at H
    exact H.congr (fun k => by dsimp [err,v,d] <;> ring)
  · intro k c x p N hc hx hEnd hp hp'
    let H : ℕ := (k+3)^8
    let σ := (v k)^2
    have HH : 2 ≤ H := by
      have H₃ : 3 ≤ k+3 := by omega
      exact (by decide : 2≤(3:ℕ)^8).trans (Nat.pow_le_pow_left H₃ _)
    have hσ : 0 < σ := sq_pos_of_pos (hv k)
    have hv₁ : v k ≤ 1 := by
      apply inv_le_one_of_one_le₀
      dsimp [v]
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hσ' : σ ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (hv k).le hv₁ 2
    have Hcast : (H:ℝ) = (d k)^8 := by dsimp [H,d]; push_cast; norm_num
    have hτ : 1/(4*(H:ℝ)*σ^2) = (v k)^4/4 := by
      rw [Hcast]
      dsimp [σ,v,d]
      field_simp [show (k:ℝ)+3 ≠ 0 by positivity]
      ring
    have hτ' : 1/(4*(H:ℝ)*σ^2) ≤ 1/2 := by
      rw [hτ]
      have HE : (v k)^4 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (hv k).le hv₁ 4
      linarith
    have HE := HK c (s^k) x p σ H N hc (pow_pos hs₀ _) hx hEnd HH hp hp' hσ hσ' hτ'
    rw [hτ,Hcast] at HE
    have Hpow : ((d k)^8)^6 = (d k)^48 := by rw [← pow_mul]
    rw [Hpow] at HE
    have Hinv : ((d k)^8)⁻¹ = (v k)^8 := by rw [← inv_pow]
    rw [div_eq_mul_inv 2 ((d k)^8),div_eq_mul_inv K ((d k)^8),Hinv] at HE
    exact HE


theorem square_root_natural_arc_rate (s c₀ c₁ : ℝ) (hs : 1 < s) (hc₀ : 0 < c₀)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ err : ℕ → ℝ, (∀ k, 0 ≤ err k) ∧ Tendsto (fun k : ℕ => (k:ℝ)*err k) atTop (𝓝 0) ∧
      ∀ (k : ℕ) (D p : ℝ), D/(s^k)^2 ∈ Set.Icc c₀ c₁ → 0 ≤ p →
      ((naturalSamples (s^k) a b).filter
        (fun j : ℕ => Int.fract (Real.sqrt ((j:ℝ)^2+D)) < p)).card/s^k ≤
        p*(((naturalSamples (s^k) a b).card:ℝ)/s^k)+err k := by
  classical
  have hb : 0 < b := ha.trans_lt hab
  obtain ⟨err,hen,herr,HE⟩ := square_root_arc_rate s c₀ c₁ (b+2) hs hc₀ (by linarith)
  refine ⟨err,hen,herr,?_⟩
  intro k D p hD hp
  let R := s^k
  have hR : 0 < R := pow_pos (by linarith) _
  have hR' : 1 ≤ R := one_le_pow₀ hs.le
  let S := naturalSamples R a b
  let l := ⌈a*R⌉₊
  let r := ⌈b*R⌉₊
  let N := r-l
  have hlr : l ≤ r := Nat.ceil_mono (mul_le_mul_of_nonneg_right hab.le hR.le)
  have hc : S.card = N := Nat.card_Ico l r
  let c := D/R^2
  let x := (l:ℝ)/R
  let F := fun j : ℕ => Int.fract (Real.sqrt ((j:ℝ)^2+D)) < p
  let f := fun j : ℕ => Int.fract (R*Real.sqrt ((x+(j:ℝ)/R)^2+c)) < p
  by_cases hp' : p ≤ 1
  · have hEnd : x+((N+1:ℕ):ℝ)/R ≤ b+2 := by
      have HU := Nat.ceil_lt_add_one (mul_nonneg hb.le hR.le)
      have Hr : (r:ℝ) < b*R+1 := HU
      have HN : l+(N+1)=r+1 := by dsimp [N]; omega
      have HE : x+((N+1:ℕ):ℝ)/R = ((r:ℝ)+1)/R := by
        dsimp only [x]
        rw [← add_div,← Nat.cast_add,HN,Nat.cast_add,Nat.cast_one]
      rw [HE]
      apply (div_le_iff₀ hR).2
      linarith only [Hr,hR',show (b+2)*R=b*R+2*R by ring]
    have Hk := HE k c x p N hD (by dsimp [x]; positivity) hEnd hp hp'
    have HS : (S.filter F).card = ((range N).filter f).card := by
      rw [card_eq_sum_ones,card_eq_sum_ones,sum_filter,sum_filter]
      change (∑ j ∈ Finset.Ico l r, if F j then (1:ℕ) else 0) =
        ∑ j ∈ range N, if f j then 1 else 0
      rw [sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro j hj
      have Heq : Real.sqrt (((l+j:ℕ):ℝ)^2+D) =
          R*Real.sqrt ((x+(j:ℝ)/R)^2+c) := by
        have HH : (((l+j:ℕ):ℝ)^2+D) = R^2*((x+(j:ℝ)/R)^2+c) := by
          dsimp [x,c]
          push_cast
          field_simp [hR.ne']
        rw [HH,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le]
      simp only [F,f,Heq]
    change ((S.filter F).card:ℝ)/R ≤ p*((S.card:ℝ)/R)+err k
    rw [HS,hc]
    exact Hk
  · have H : (S.filter F).card ≤ S.card := card_le_card (filter_subset _ _)
    have H' : ((S.filter F).card:ℝ) ≤ S.card := by exact_mod_cast H
    change ((S.filter F).card:ℝ)/R ≤ p*((S.card:ℝ)/R)+err k
    apply (div_le_div_of_nonneg_right H' hR.le).trans
    have H₀ := mul_le_mul_of_nonneg_right (show (1:ℝ)≤p by linarith)
      (div_nonneg (Nat.cast_nonneg S.card) hR.le)
    linarith only [H₀,hen k]

end ErdosT3
