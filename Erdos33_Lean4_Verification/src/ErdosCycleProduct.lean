import ErdosCycleLedger
import ErdosPhase

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

noncomputable def cyclePeak (r : ℕ) (q : ℝ) (a t : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((∑ j ∈ range r, a j*t j)/(q-1)+(∑ j ∈ range (i+1), a j*t j))/t i

theorem cycle_peak_above_mass (r : ℕ) (q : ℝ) (hq : 1 < q) (a t : ℕ → ℝ)
    (ha : ∀ i < r, 0 < a i) (ht : ∀ i < r, 0 < t i)
    (i : ℕ) (hi : i < r) : a i < cyclePeak r q a t i := by
  unfold cyclePeak
  apply (lt_div_iff₀ (ht i hi)).2
  rw [sum_range_succ]
  have HB : 0 < ∑ j ∈ range r, a j*t j := by
    exact Finset.sum_pos (fun j hj => mul_pos (ha j (Finset.mem_range.mp hj)) (ht j (Finset.mem_range.mp hj)))
      (Finset.nonempty_range_iff.mpr (by omega))
  have HP : 0 ≤ ∑ j ∈ range i, a j*t j := Finset.sum_nonneg (fun j hj =>
    mul_nonneg (ha j ((Finset.mem_range.mp hj).trans hi)).le (ht j ((Finset.mem_range.mp hj).trans hi)).le)
  linarith only [HP,div_pos HB (show 0 < q-1 by linarith)]

theorem cycle_phase_product_physical (r : ℕ) (hr : 0 < r) (q : ℝ) (hq : 1 < q)
    (a t : ℕ → ℝ) (ha : ∀ i < r, 0 < a i) (ht : ∀ i < r, 0 < t i) :
    ∏ i ∈ range r, (1-a i/(cyclePeak r q a t i)) = 1/q := by
  let P := cyclePeak r q a t
  let x := fun i : ℕ => if i=0 then P (r-1)*t (r-1)/q else P (i-1)*t (i-1)
  have hq₀ : 0 < q := by linarith
  have hp (i : ℕ) (hi : i < r) : 0 < P i := (ha i hi).trans (cycle_peak_above_mass r q hq a t ha ht i hi)
  have Hx (i : ℕ) (hi : i≤ r) : 0 < x i := by
    unfold x
    split_ifs with h
    · exact div_pos (mul_pos (hp _ (by omega)) (ht _ (by omega))) hq₀
    · exact mul_pos (hp _ (by omega)) (ht _ (by omega))
  have hRec₀ : P 0=a 0+P (r-1)*t (r-1)/(q*t 0) :=
    (phase_ledger_recurrence r q hq a t ht).2 hr
  have hRec (i : ℕ) (hi : i+1 < r) : P (i+1)=a (i+1)+P i*t i/t (i+1) :=
    (phase_ledger_recurrence r q hq a t ht).1 i hi
  have HP (i : ℕ) (hi : i < r) : 1-a i/P i=x i/x (i+1) := by
    have HX : x (i+1)=P i*t i := by unfold x; simp
    rw [HX]
    have hPi := (hp i hi).ne'
    have hTi := (ht i hi).ne'
    rcases Nat.eq_zero_or_pos i with rfl|h
    · have HE := (eq_div_iff (show q*t 0 ≠ 0 by positivity)).mp
        (show P 0-a 0=P (r-1)*t (r-1)/(q*t 0) by rw [hRec₀]; ring)
      simp only [x,if_pos rfl]
      field_simp [hPi,hTi,hq₀.ne']
      nlinarith only [congrArg (fun x : ℝ => x*P 0) HE]
    · have HE := (eq_div_iff hTi).mp
        (show P i-a i=P (i-1)*t (i-1)/t i by
          have HH := hRec (i-1) (by omega)
          rw [show i-1+1=i by omega] at HH
          linarith only [HH])
      simp only [x,if_neg h.ne']
      field_simp [hPi,hTi]
      nlinarith only [congrArg (fun x : ℝ => x*P i) HE]
  let X := fun i => if i≤ r then x i else 1
  have hx (i : ℕ) : X i ≠ 0 := by
    unfold X
    split_ifs with h
    · exact (Hx i h).ne'
    · norm_num
  have HP' (i : ℕ) (hi : i < r) : 1-a i/P i=X i/X (i+1) := by
    simpa only [X,if_pos hi.le,if_pos (show i+1≤ r by omega)] using HP i hi
  -- Telescope through the positive boundary values instead; prices
  -- outside the cycle never occur in the product.
  calc
    _ = ∏ i ∈ range r, (X i/X (i+1)) := by
      exact Finset.prod_congr rfl (fun i hi => HP' i (Finset.mem_range.mp hi))
    _ = X 0 / X r := telescope_ratio X hx r
    _ = _ := by
      simp only [X,if_pos (Nat.zero_le _),if_pos le_rfl,x,if_pos rfl,if_neg hr.ne']
      have h := (hp (r-1) (by omega)).ne'
      have h' := (ht (r-1) (by omega)).ne'
      field_simp [h,h',hq₀.ne'] <;> ring

end ErdosT3
