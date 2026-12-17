import ErdosAsymmetricScales
import ErdosOrderedPeaks

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

/-- Exact limsup of the count of distinct physical offsets, not just
    their multiplicity-counted ledger. Finite seeds do not affect it. -/
theorem inter_asymmetric_count_limsup (q t : ℝ) (hq : 1 < q) (ht : 1 < t) (htq : t < q)
    (seed : Finset ℕ) :
    limsup (interOrdered q t hq ht htq seed).ratio atTop =
      Real.sqrt (q^2-1)/(q-1)*max (q+t) (q+q/t) := by
  let b := interOrdered q t hq ht htq seed
  let κ := Real.sqrt (q^2-1)
  let C₀ := κ/(q-1)*(q+t)
  let C₁ := κ/(q-1)*(q+q/t)
  have hq₀ : 0 < q := by linarith
  have ht₀ : 0 < t := by linarith
  obtain ⟨HA,HB⟩ := inter_two_ledgers q t hq ht htq seed
  have helper (v : ℕ → ℕ)
      (hv : ∀ p : ℕ, p < 2 → Tendsto (fun j : ℕ => Real.sqrt (v (2*j+p))/q^j) atTop
        (𝓝 (if p=0 then 2 else 2*t))) (p : ℕ) (hp : p < 2) :
      Tendsto (fun j : ℕ => b.ledger (2*j+p)/Real.sqrt (v (2*j+p))) atTop
        (𝓝 (if p=0 then C₀ else C₁)) := by
    have Q (x : ℕ → ℝ) (y : ℕ → ℕ) (a c : ℝ) (hc : c ≠ 0)
        (Hx : Tendsto (fun j : ℕ => x j/q^j) atTop (𝓝 a))
        (Hy : Tendsto (fun j : ℕ => Real.sqrt (y j)/q^j) atTop (𝓝 c)) :
        Tendsto (fun j : ℕ => x j/Real.sqrt (y j)) atTop (𝓝 (a/c)) := by
      exact (Hx.div Hy hc).congr (fun j =>
        div_div_div_cancel_right₀ (pow_ne_zero j hq₀.ne') (x j) (Real.sqrt (y j)))
    have H : p=0 ∨ p=1 := by omega
    rcases H with rfl|rfl
    · have h := Q (fun j => b.ledger (2*j+0)) (fun j => v (2*j+0))
        (2*κ*(q+t)/(q-1)) 2 (by norm_num)
        (by simpa only [add_zero] using HA) (by simpa using hv 0 (by decide))
      rw [show (2*κ*(q+t)/(q-1))/2=C₀ by unfold C₀; ring] at h
      rw [if_pos rfl]
      exact h
    · have h := Q (fun j => b.ledger (2*j+1)) (fun j => v (2*j+1))
        (2*κ*q*(1+t)/(q-1)) (2*t) (by positivity)
        HB (by simpa using hv 1 (by decide))
      have H : (2*κ*q*(1+t)/(q-1))/(2*t)=C₁ := by
        unfold C₁
        field_simp [ht₀.ne',show q-1 ≠ 0 by linarith] <;> ring
      rw [H] at h
      rw [if_neg (by decide : (1:ℕ) ≠ 0)]
      exact h
  have H := b.limsup_from_phase_limits C₀ C₁
    (helper b.lo (fun p hp => (inter_root_endpoints q t hq ht p hp).1))
    (helper b.hi (fun p hp => (inter_root_endpoints q t hq ht p hp).2))
  change limsup b.ratio atTop = _
  rw [H]
  exact (mul_max_of_nonneg (q+t) (q+q/t) (div_nonneg (Real.sqrt_nonneg _) (by linarith) : 0 ≤ κ/(q-1))).symm

end ErdosT3
