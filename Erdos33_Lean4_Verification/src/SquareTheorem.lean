import SquareLimits
namespace SquareResidual
noncomputable section
open Filter Finset
open scoped Topology

/-- Equivalent arithmetic expression for the block origin. -/
theorem report_start (s : ℝ) (k : ℕ) : b s k = ⌊(s^2)^k⌋₊ := by
  unfold b
  rw [←pow_mul,←pow_mul,mul_comm]

lemma positive_member (s : ℝ) (hs : 4/3≤s) {n : ℕ} (h : A s n) : 0<n := by
  rcases h with rfl|rfl|⟨k,hk⟩
  · decide
  · decide
  · have H := (block_bounds _ _ _ hk).1
    have B := b_ge_one s (by linarith) k
    unfold lo at H
    omega

def realRatio (s x : ℝ) : ℝ := count s ⌊x⌋₊ / Real.sqrt x

theorem limsup_real (s : ℝ) (hs : 4/3≤s) :
    limsup (realRatio s) atTop = constant s := by
  have up (e : ℝ) (he : 0<e) : ∀ᶠ x : ℝ in atTop, realRatio s x≤constant s+e := by
    have H := tendsto_nat_floor_atTop (α := ℝ)
    filter_upwards [H.eventually (upper_eventually s hs e he),eventually_ge_atTop (1:ℝ)] with x hx hx1
    have hpos : (1:ℕ)≤⌊x⌋₊ := Nat.le_floor (by simpa using hx1)
    have hR : 0<Real.sqrt (⌊x⌋₊:ℕ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0<⌊x⌋₊ by omega))
    have hsq : Real.sqrt (⌊x⌋₊:ℕ)≤Real.sqrt x := Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
    exact (div_le_div_of_nonneg_left (by unfold count; positivity) hR hsq).trans hx
  have ub : {v : ℝ | ∀ᶠ x : ℝ in atTop, realRatio s x ≤ v}.Nonempty :=
    ⟨_,up 1 (by norm_num)⟩
  have lb : ∀ v : ℝ, (∀ᶠ x : ℝ in atTop, realRatio s x ≤ v) → constant s≤v := by
    intro v hv
    have H : Tendsto (fun k : ℕ => (hi s k:ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hi_infty s hs)
    have E := H.eventually hv
    apply le_of_tendsto (endpoint_limit s hs)
    simpa [realRatio,ratio] using E
  rw [limsup_eq]
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro e he
    exact csInf_le ⟨constant s,fun v hv => lb v hv⟩ (up e he)
  · exact le_csInf ub (fun v hv => lb v hv)

theorem certified_real_4_3 :
    (∀ n : ℕ, 0<n → ∃ a v : ℕ, 0<a ∧ A (4/3) a ∧ n=a+v^2) ∧
    limsup (realRatio (4/3)) atTop = 20*Real.sqrt 7/9 := by
  refine ⟨?_,(limsup_real _ (by norm_num)).trans constants_4_3⟩
  intro n hn
  obtain ⟨a,v,ha,hv⟩:=covers_4_3 n hn
  exact ⟨a,v,positive_member _ (by norm_num) ha,ha,hv⟩

theorem certified_real_27_20 :
    (∀ n : ℕ, 0<n → ∃ a v : ℕ, 0<a ∧ A (27/20) a ∧ n=a+v^2) ∧
    limsup (realRatio (27/20)) atTop = 27*Real.sqrt 371441/2800 := by
  refine ⟨?_,(limsup_real _ (by norm_num)).trans constants_27_20⟩
  intro n hn
  obtain ⟨a,v,ha,hv⟩:=covers_27_20 n hn
  exact ⟨a,v,positive_member _ (by norm_num) ha,ha,hv⟩

def golden : ℝ := (1+Real.sqrt 5)/2
def referenceCost : ℝ := 2*Real.sqrt (golden^5)

theorem reference_cost_comparison :
    constant (27/20) < constant (4/3) ∧ constant (4/3) < referenceCost := by
  rw [constants_4_3,constants_27_20]
  have h1 : (27*Real.sqrt 371441/2800)^2 = (27^2*371441/2800^2:ℝ) := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  have h2 : (20*Real.sqrt 7/9)^2 = (2800/81:ℝ) := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have s5 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have st : 2<Real.sqrt 5 := by
    by_contra! h
    nlinarith [Real.sqrt_nonneg 5,mul_nonneg (sub_nonneg.mpr h) (show 0≤2+Real.sqrt 5 by positivity)]
  have hg : 3/2<golden := by unfold golden; linarith
  have g2 : golden^2=golden+1 := by unfold golden; nlinarith
  have g3 : golden^3=2*golden+1 := by rw [pow_succ,g2]; nlinarith
  have g4 : golden^4=3*golden+2 := by rw [pow_succ,g3]; nlinarith
  have g5 : golden^5=5*golden+3 := by rw [pow_succ,g4]; nlinarith
  have hp : 0≤golden^5 := pow_nonneg (by linarith) _
  have hv : referenceCost^2=20*golden+12 := by unfold referenceCost; rw [mul_pow,Real.sq_sqrt hp,g5]; ring
  have sq1 : (27*Real.sqrt 371441/2800)^2 < (20*Real.sqrt 7/9)^2 := by rw [h1,h2]; norm_num
  have sq2 : (20*Real.sqrt 7/9)^2<referenceCost^2 := by rw [h2,hv]; linarith
  constructor
  · by_contra! hn
    have h := mul_nonneg (sub_nonneg.mpr hn)
      (show 0≤27*Real.sqrt 371441/2800+20*Real.sqrt 7/9 by positivity)
    nlinarith only [h,sq1]
  · by_contra! hn
    have h := mul_nonneg (sub_nonneg.mpr hn)
      (show 0≤20*Real.sqrt 7/9+referenceCost by unfold referenceCost; positivity)
    nlinarith only [h,sq2]

#print axioms certified_real_4_3
#print axioms certified_real_27_20
#print axioms reference_cost_comparison
end
end SquareResidual
