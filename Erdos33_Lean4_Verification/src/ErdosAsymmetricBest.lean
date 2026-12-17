import ErdosAsymmetricPeaks
import ErdosAsymmetricCover

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem phase_unique_strict (q t : ℝ) (hq : 1 < q) (ht : 0 < t)
    (hne : t ≠ Real.sqrt q) :
    q+Real.sqrt q < max (q+t) (q+q/t) := by
  have Hq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have HE : (Real.sqrt q)^2=q := Real.sq_sqrt (by linarith)
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := mul_lt_mul_of_pos_left h Hq
    have H : Real.sqrt q < q/t := (lt_div_iff₀ ht).2 (by nlinarith only [hh,HE])
    exact (add_lt_add_left H q).trans_le (le_max_right _ _)
  · exact (add_lt_add_left h q).trans_le (le_max_left _ _)

theorem sqrt_phase_admissible (q : ℝ) (hq : 1<q) :
    1 < Real.sqrt q ∧ Real.sqrt q < q := by
  have hQ : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have HE : (Real.sqrt q)^2=q := Real.sq_sqrt (by linarith)
  have H : 1 < Real.sqrt q := by
    apply lt_of_not_ge
    intro h
    have HH := mul_nonneg (show 0 ≤ 1-Real.sqrt q by linarith)
      (show 0 ≤ 1+Real.sqrt q by linarith)
    nlinarith only [HH,HE,hq]
  have HH := mul_pos (show 0 < Real.sqrt q-1 by linarith) hQ
  exact ⟨H,by nlinarith only [HE,HH]⟩

theorem inter_sqrt_phase_minimum (q : ℝ) (hq : 1<q) (seed : Finset ℕ) :
    let ht := (sqrt_phase_admissible q hq).1
    let htq := (sqrt_phase_admissible q hq).2
    let opt := (interOrdered q (Real.sqrt q) hq ht htq seed).ratio
    limsup opt atTop = Real.sqrt (q^2-1)/(q-1)*(q+Real.sqrt q) ∧
    ∀ (t : ℝ) (ht : 1<t) (htq : t<q), t ≠ Real.sqrt q →
      limsup opt atTop < limsup (interOrdered q t hq ht htq seed).ratio atTop := by
  dsimp only
  constructor
  · rw [inter_asymmetric_count_limsup, phase_attained q hq]
  · intro t ht htq h
    rw [inter_asymmetric_count_limsup q (Real.sqrt q),inter_asymmetric_count_limsup q t,phase_attained q hq]
    have Hκ : 0 < Real.sqrt (q^2-1) := Real.sqrt_pos.mpr (by
      nlinarith only [mul_pos (show 0 < q-1 by linarith) (show 0 < q+1 by linarith)])
    exact mul_lt_mul_of_pos_left (phase_unique_strict q t hq (by linarith) h) (div_pos Hκ (by linarith))

end ErdosT3
