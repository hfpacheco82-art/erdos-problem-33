import ErdosAsymmetricOrder

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem root_geometric_limit (q a E F : ℝ) (hq : 1 < q) (ha : 0≤ a) (v : ℕ → ℕ)
    (H : ∀ j, |(v j:ℝ)-4*(a*q^j)^2| ≤ E+F*q^j) :
    Tendsto (fun j : ℕ => Real.sqrt (v j)/q^j) atTop (𝓝 (2*a)) := by
  have HQ : 0 < q := by linarith
  have HI : Tendsto (fun k : ℕ => 1/q^k) atTop (𝓝 0) := by
    simpa [div_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ 1/q) ((div_lt_iff₀ HQ).2 (by simpa using hq)))
  have Hb : Tendsto (fun k : ℕ => E*(1/q^k)^2+F*(1/q^k)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      (((HI.pow 2).const_mul E).add (HI.const_mul F))
  have HL : Tendsto (fun k : ℕ => (v k:ℝ)/(q^k)^2) atTop (𝓝 (4*a^2)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) Hb
    have hQ : 0 < q^k := pow_pos HQ _
    have HE : (v k:ℝ)/(q^k)^2-4*a^2 = ((v k:ℝ)-4*(a*q^k)^2)/(q^k)^2 := by
      field_simp [hQ.ne'] <;> ring
    rw [HE,abs_div,abs_of_pos (pow_pos hQ _)]
    apply (div_le_iff₀ (pow_pos hQ _)).mpr
    convert H k using 1
    field_simp [hQ.ne'] <;> ring
  have HE : Real.sqrt (4*a^2)=2*a := by
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq ha,show Real.sqrt 4=2 by norm_num]
  rw [← HE]
  refine (Real.continuous_sqrt.continuousAt.tendsto.comp HL).congr (fun k => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity : 0≤ q^k)]

theorem inter_root_endpoints (q t : ℝ) (hq : 1 < q) (ht : 1 < t) (p : ℕ) (hp : p < 2) :
    Tendsto (fun j : ℕ => Real.sqrt (interLo q t (2*j+p))/q^j) atTop
      (𝓝 (if p=0 then 2 else 2*t)) ∧
    Tendsto (fun j : ℕ => Real.sqrt (interHi q t (2*j+p))/q^j) atTop
      (𝓝 (if p=0 then 2 else 2*t)) := by
  let a := if p=0 then (1:ℝ) else t
  have ha : 0 ≤ a := by dsimp [a]; split_ifs <;> linarith
  have HA (j : ℕ) : interRad q t (2*j+p)=a*q^j := by
    have H : p=0 ∨ p=1 := by omega
    rcases H with rfl|rfl
    · simp [a,inter_rad_even]
    · simp [a,inter_rad_odd]
  have HE : 2*a=(if p=0 then 2 else 2*t) := by dsimp [a]; split_ifs <;> norm_num
  rw [← HE]
  constructor
  · apply root_geometric_limit q a 4 0 hq ha
    intro k
    rw [← HA k,zero_mul,add_zero]
    exact inter_lo_error q t _
  · apply root_geometric_limit q a 20 (8*Real.sqrt (q^2-1)*a) hq ha
    intro k
    rw [← HA k]
    have H := inter_hi_error q t hq (by linarith) (2*k+p)
    rw [HA k] at H
    convert H using 1
    · rw [HA k]
    · ring

theorem split_geometric_ledger (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (2*k), f i = (∑ j ∈ range k, f (2*j))+(∑ j ∈ range k, f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    simp only [Finset.sum_range_succ]
    ring

theorem inter_two_ledgers (q t : ℝ) (hq : 1 < q) (ht : 1 < t) (htq : t < q) (seed : Finset ℕ) :
    let b := interOrdered q t hq ht htq seed
    let κ := Real.sqrt (q^2-1)
    Tendsto (fun j : ℕ => b.ledger (2*j)/q^j) atTop (𝓝 (2*κ*(q+t)/(q-1))) ∧
    Tendsto (fun j : ℕ => b.ledger (2*j+1)/q^j) atTop (𝓝 (2*κ*q*(1+t)/(q-1))) := by
  dsimp only
  let f := fun k => (interWidth q t k:ℝ)
  let κ := Real.sqrt (q^2-1)
  have he (j : ℕ) : |f (2*j)-(2*κ)*q^j| ≤ 4 := by
    have H := inter_width_error q t hq (by linarith) (2*j)
    rw [inter_rad_even] at H
    exact H
  have ho (j : ℕ) : |f (2*j+1)-(2*κ*t)*q^j| ≤ 4 := by
    have H := inter_width_error q t hq (by linarith) (2*j+1)
    rw [inter_rad_odd] at H
    change |(interWidth q t (2*j+1):ℝ)-2*κ*t*q^j| ≤ 4
    rw [show 2*κ*t*q^j=2*Real.sqrt (q^2-1)*(t*q^j) by dsimp [κ]; ring]
    exact H
  obtain ⟨H₀,H₁⟩ := two_family_ledgers q t κ 4 hq (fun j => f (2*j)) (fun j => f (2*j+1)) he ho
  constructor
  · refine H₀.congr (fun j => ?_)
    unfold OrderedBlocks.ledger
    change _ = (∑ i ∈ range (2*j+1), ((interBlock q t i).card:ℝ))/q^j
    congr 1
    simp_rw [inter_block_card]
    change _ = ∑ i ∈ range (2*j+1), f i
    conv_rhs => rw [Finset.sum_range_succ,split_geometric_ledger]
    simp only [Finset.sum_range_succ]
    ring
  · refine H₁.congr (fun j => ?_)
    unfold OrderedBlocks.ledger
    change _ = (∑ i ∈ range (2*j+1+1), ((interBlock q t i).card:ℝ))/q^j
    congr 1
    simp_rw [inter_block_card]
    change _ = ∑ i ∈ range (2*j+1+1), f i
    rw [show 2*j+1+1=2*(j+1) by omega,split_geometric_ledger]

end ErdosT3
