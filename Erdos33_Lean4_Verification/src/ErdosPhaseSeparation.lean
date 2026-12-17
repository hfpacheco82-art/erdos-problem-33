import ErdosOscillation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace ErdosT3

open Matrix Finset
open scoped BigOperators

theorem vandermonde_moments_injective {n : ℕ} (v w : Fin n → ℝ)
    (hv : Function.Injective v) (hw : ∀ k : Fin n, ∑ i, w i*(v i)^k.val = 0) : w=0 := by
  let A := (Matrix.vandermonde v)ᵀ
  have hn : A.det ≠ 0 := by
    unfold A
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv
  apply Matrix.eq_zero_of_mulVec_eq_zero hn
  ext k
  change (∑ i, v i ^ k.val * w i)=0
  simpa only [mul_comm] using hw k

/-- At each point of the common positive domain, the candidate successive
    nonconstant jets of distinct shifted square roots have full rank.
    This is the algebraic step; the derivative calculation is separate. -/
theorem shifted_jet_moments {n : ℕ} (c w : Fin n → ℝ) (x : ℝ)
    (hc : Function.Injective c) (hx : ∀ i, 0<x+c i)
    (H : ∀ k : Fin n, ∑ i, (w i/Real.sqrt (x+c i))*((x+c i)⁻¹)^k.val = 0) :
    w = 0 := by
  have hv : Function.Injective (fun i => (x+c i)⁻¹) := by
    intro i j h
    apply hc
    exact add_left_cancel (inv_injective h)
  have he := vandermonde_moments_injective _ _ hv H
  ext i
  have hi : Real.sqrt (x+c i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hx i))
  have HH : w i/Real.sqrt (x+c i)=0 := congrFun he i
  exact (div_eq_zero_iff.mp HH).resolve_right hi

#print axioms vandermonde_moments_injective
#print axioms shifted_jet_moments

end ErdosT3
