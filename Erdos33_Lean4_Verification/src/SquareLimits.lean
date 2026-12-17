import SquareCount
import Mathlib.Topology.Algebra.Order.LiminfLimsup
namespace SquareResidual
noncomputable section
open Finset Filter
open scoped BigOperators Topology

lemma invscale (s : ℝ) (hs : 4/3≤s) :
    Tendsto (fun k : ℕ => 1/s^k) atTop (𝓝 0) := by
  have H : (0:ℝ)≤1/s ∧ 1/s<1 := by constructor <;> first | positivity | (apply (div_lt_iff₀ (by linarith)).2; linarith)
  simpa [div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one H.1 H.2

lemma linear_scale_zero (s : ℝ) (hs : 4/3≤s) :
    Tendsto (fun k : ℕ => (k:ℝ)/s^k) atTop (𝓝 0) :=
  by simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (show 1<s by linarith)

lemma sumw_scale (s : ℝ) (hs : 4/3≤s) :
    Tendsto (fun k : ℕ => sumw s k/s^k) atTop (𝓝 (2*constant s)) := by
  have SP : 0<s := by linarith
  have SM : 0<s-1 := by linarith
  let c := 2*coef s/(s-1)
  have hc : 0≤c := div_nonneg (mul_nonneg (by norm_num) (coef_pos s hs).le) SM.le
  have H : Tendsto (fun k : ℕ => 4*((k:ℝ)/s^k)+(4+c)*(1/s^k)) atTop (𝓝 0) := by
    simpa using ((linear_scale_zero s hs).const_mul 4).add ((invscale s hs).const_mul (4+c))
  apply tendsto_iff_dist_tendsto_zero.2
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) H
  have hp : 0<s^k := by positivity
  have eq : sumw s k/s^k-2*constant s =
      (sumw s k-2*coef s*((s^(k+1)-1)/(s-1))-c)/s^k := by
    unfold c constant
    rw [pow_succ]
    field_simp [ne_of_gt hp,ne_of_gt SM]
    ring
  rw [eq,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  have B := (abs_sub _ c).trans (add_le_add_right (sumw_error s hs k) _)
  rw [abs_of_nonneg hc] at B
  convert B using 1
  field_simp [ne_of_gt hp]
  ring

lemma lohi_scale (s : ℝ) (hs : 4/3≤s) (p : ℕ→ℕ)
    (he : ∀ k, |(p k:ℝ)-4*(s^k)^2|≤20+8*coef s*s^k) :
    Tendsto (fun k : ℕ => (p k:ℝ)/(s^k)^2) atTop (𝓝 4) := by
  have SP : 0<s := by linarith
  have H : Tendsto (fun k : ℕ => 20*(1/s^k)^2+8*coef s*(1/s^k)) atTop (𝓝 0) := by
    simpa using (((invscale s hs).pow 2).const_mul 20).add ((invscale s hs).const_mul (8*coef s))
  apply tendsto_iff_dist_tendsto_zero.2
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) H
  have hp : 0<s^k := by positivity
  have hsq : 0<(s^k)^2 := by positivity
  have eq : (p k:ℝ)/(s^k)^2-4 = ((p k:ℝ)-4*(s^k)^2)/(s^k)^2 := by
    field_simp [ne_of_gt hp]; ring
  rw [eq,abs_div,abs_of_pos hsq]
  apply (div_le_iff₀ hsq).2
  convert he k using 1
  field_simp [ne_of_gt hp]
  ring

lemma sqrt_scale (s : ℝ) (hs : 4/3≤s) (p : ℕ→ℕ)
    (he : ∀ k, |(p k:ℝ)-4*(s^k)^2|≤20+8*coef s*s^k) :
    Tendsto (fun k : ℕ => Real.sqrt (p k:ℝ)/s^k) atTop (𝓝 2) := by
  have SP : 0<s := by linarith
  have H := Real.continuous_sqrt.continuousAt.tendsto.comp (lohi_scale s hs p he)
  have E : Real.sqrt (4:ℝ)=2 := by norm_num
  rw [E] at H
  convert H using 1
  ext k
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity : 0≤s^k)]

lemma lo_bound (s : ℝ) (hs : 4/3≤s) (k : ℕ) :
    |(lo s k:ℝ)-4*(s^k)^2|≤20+8*coef s*s^k :=
  (lo_error s k).trans (by
    have SP : 0<s := by linarith
    nlinarith [mul_nonneg (coef_pos s hs).le (show 0≤s^k by positivity)])

lemma shifted_bound_limit (s : ℝ) (hs : 4/3≤s) (c : ℝ) (p : ℕ→ℕ)
    (he : ∀ k, |(p k:ℝ)-4*(s^k)^2|≤20+8*coef s*s^k) :
    Tendsto (fun k : ℕ => (sumw s k+c)/Real.sqrt (p k:ℝ)) atTop (𝓝 (constant s)) := by
  have SP : 0<s := by linarith
  have H : Tendsto (fun k : ℕ => sumw s k/s^k+c*(1/s^k)) atTop (𝓝 (2*constant s)) := by
    simpa using (sumw_scale s hs).add ((invscale s hs).const_mul c)
  have J := H.div (sqrt_scale s hs p he) (by norm_num)
  convert J using 1
  · ext k
    have hp : s^k≠0 := by positivity
    by_cases h : Real.sqrt (p k:ℝ)=0
    · simp [h]
    · field_simp
  · ring_nf

theorem upper_eventually (s : ℝ) (hs : 4/3≤s) (e : ℝ) (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, ratio s n≤constant s+e := by
  have H := shifted_bound_limit s hs 2 (lo s) (lo_bound s hs)
  have E := H.eventually (gt_mem_nhds (show constant s<constant s+e by linarith))
  obtain ⟨K,hK⟩:=eventually_atTop.1 ((separated s hs).and E)
  have sep : ∀ i≥K,hi s i<lo s (i+1) := fun i hi => (hK i hi).1
  apply eventually_atTop.2
  use lo s K
  intro n hn
  obtain ⟨k,hk,hlo,hhi⟩:=locate s hs K n sep hn
  have hpos : 0<lo s k := by unfold lo; have := b_ge_one s (by linarith) k; omega
  have hsqrt : 0<Real.sqrt (lo s k:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
  have hmono : Real.sqrt (lo s k:ℝ) ≤ Real.sqrt (n:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hlo)
  have hne : 0<Real.sqrt (n:ℝ) := hsqrt.trans_le hmono
  have hc := count_upper s K k n hk sep hhi
  have Hlim : (sumw s k+2)/Real.sqrt (lo s k:ℝ)<constant s+e := (hK k hk).2
  unfold ratio
  calc
    _ ≤ (sumw s k+2)/Real.sqrt (n:ℝ) := div_le_div_of_nonneg_right (by linarith) hne.le
    _ ≤ (sumw s k+2)/Real.sqrt (lo s k:ℝ) :=
      div_le_div_of_nonneg_left (by unfold sumw; positivity) hsqrt hmono
    _ ≤ _ := Hlim.le

theorem endpoint_limit (s : ℝ) (hs : 4/3≤s) :
    Tendsto (fun k => ratio s (hi s k)) atTop (𝓝 (constant s)) := by
  obtain ⟨K,hK⟩:=eventually_atTop.1 (separated s hs)
  let d := ∑ j ∈ range K,(w s j:ℝ)
  have L := shifted_bound_limit s hs (-d) (hi s) (hi_error s hs)
  have U := shifted_bound_limit s hs 2 (hi s) (hi_error s hs)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
  · filter_upwards [eventually_ge_atTop K] with k hk
    unfold ratio
    rw [← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right (count_lower s K k hk hK) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop K] with k hk
    unfold ratio
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith [count_upper s K k (hi s k) hk hK (hK k hk)]

theorem limsup_nat (s : ℝ) (hs : 4/3≤s) : limsup (ratio s) atTop = constant s := by
  have safe : ∀ n : ℕ, 0≤ratio s n := by intro n; unfold ratio count; positivity
  have ub : {v : ℝ | ∀ᶠ n : ℕ in atTop, ratio s n ≤ v}.Nonempty :=
    ⟨_,upper_eventually s hs 1 (by norm_num)⟩
  have lb : ∀ v : ℝ, (∀ᶠ n : ℕ in atTop, ratio s n ≤ v) → constant s≤v := by
    intro v hv
    have E := (hi_infty s hs).eventually hv
    exact le_of_tendsto (endpoint_limit s hs) E
  rw [limsup_eq]
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro e he
    exact csInf_le ⟨constant s,fun v hv => lb v hv⟩ (upper_eventually s hs e he)
  · exact le_csInf ub (fun v hv => lb v hv)

theorem certified_4_3 :
    (∀ n : ℕ, 0<n → ∃ a v : ℕ, A (4/3) a ∧ n=a+v^2) ∧
    limsup (ratio (4/3)) atTop = 20*Real.sqrt 7/9 := by
  exact ⟨covers_4_3, (limsup_nat _ (by norm_num)).trans constants_4_3⟩

theorem certified_27_20 :
    (∀ n : ℕ, 0<n → ∃ a v : ℕ, A (27/20) a ∧ n=a+v^2) ∧
    limsup (ratio (27/20)) atTop = 27*Real.sqrt 371441/2800 := by
  exact ⟨covers_27_20, (limsup_nat _ (by norm_num)).trans constants_27_20⟩

#print axioms upper_eventually
#print axioms endpoint_limit
#print axioms certified_4_3
#print axioms certified_27_20
end
end SquareResidual
