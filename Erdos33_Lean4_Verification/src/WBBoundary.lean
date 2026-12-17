import WBCut
namespace ErdosT3.WB
open SquareResidual Filter Finset
open scoped Topology

theorem boundary_le (s : ℝ) (k : ℕ) :
    ((4*b s (k+2):ℕ):ℝ) ≤ 4*s^4*(s^k)^2 := by
  push_cast
  calc
    _ ≤ 4*(s^(k+2))^2 := by gcongr; exact low_b _ _
    _ = _ := by rw [pow_add]; ring

/-- Sharp at the critical coefficient, even without exceptions, for the
    nonnegative square convention. Adapted from the CP14 deletion proof. -/
theorem critical_deletion (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1=1) (k : ℕ) :
    ∀ n ≥ 4*b s (k+2), ∃ c u : ℕ, ExteriorOffset s k c ∧ n=c+u^2 := by
  intro n hn
  have hbase := b_ge_one s (by linarith) (k+2)
  let z := n/4
  let r := n%4
  let p := r%2
  let e := r/2
  have he : e≤1 := by unfold e r; omega
  have hp : p≤1 := by unfold p r; omega
  have hz : 1≤z := by unfold z; omega
  obtain ⟨j,hj,hlo,hhi⟩ := SquareResidual.scale_exists s hs h1 e z he hz
  have hjk : j≠k := by intro h; subst j; unfold z at hhi; omega
  let M := SquareResidual.T s j
  have hM : 0<M := by
    have H := SquareResidual.wpos s hs j
    unfold SquareResidual.w at H
    omega
  have H := SquareResidual.Tsq s j
  have Hz' : z-SquareResidual.b s j<M*(M+p)+2*M := by
    have E : M^2≤M*(M+p) := by rw [pow_two]; gcongr; omega
    change SquareResidual.b s (j+2)-SquareResidual.b s j≤M^2 at H
    omega
  obtain ⟨t,i,_,hi,heq⟩ := SquareResidual.fill M p hM hp M (le_refl M) _ Hz'
  refine ⟨SquareResidual.lo s j+4*i,2*t+p,Or.inr (Or.inr ⟨j,hjk,?_⟩),?_⟩
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  · have nsplit : n=4*z+2*e+p := by unfold z e p r; omega
    have ht : p=0 ∨ p=1 := by omega
    have hz' : z=SquareResidual.b s j+t*(t+p)+i := by omega
    have E : (2*t+p)^2=4*(t*(t+p))+p := by
      rcases ht with H|H <;> rw [H] <;> ring
    rw [nsplit,hz',E]
    unfold SquareResidual.lo
    rw [hj]
    omega

/-- For strictly positive squares only eight possible exceptions suffice. -/
theorem critical_positive (s : ℝ) (hs : 4/3 ≤ s) (h1 : b s 1=1) (k : ℕ) :
    ∀ n ≥ 4*b s (k+2)+8, ∃ c u : ℕ, ExteriorOffset s k c ∧ 0<u ∧ n=c+u^2 := by
  intro n hn
  have hb := b_ge_one s (by linarith) (k+2)
  obtain ⟨j,a,v,hj,ha,hv,he⟩ := shifted_block s hs h1 n (by omega)
  have hne : j ≠ k := by intro eq; subst j; omega
  exact ⟨a,v, Or.inr (Or.inr ⟨j,hne,ha⟩),hv,he⟩

theorem critical_scale (s : ℝ) (hs : 4/3 ≤ s) (d : ℕ) :
    Tendsto (fun k : ℕ => ((4*b s (k+2)+d:ℕ):ℝ)/(s^k)^2) atTop (𝓝 (4*s^4)) := by
  have ht := (invscale s hs).pow 2
  rw [zero_pow (by decide : (2:ℕ)≠0)] at ht
  have lo := (tendsto_const_nhds (x:=(4:ℝ)*s^4)).sub (ht.const_mul 4)
  have hi := (tendsto_const_nhds (x:=(4:ℝ)*s^4)).add (ht.const_mul (d:ℝ))
  rw [mul_zero,sub_zero] at lo
  rw [mul_zero,add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ ?_
  · intro k
    have H := high_b s (k+2)
    rw [pow_add] at H
    have hp : 0<s^k := pow_pos (by linarith) _
    push_cast
    rw [div_pow,one_pow,← mul_div_assoc,sub_le_iff_le_add, ← add_div, le_div_iff₀ (sq_pos_of_pos hp)]
    nlinarith only [H,Nat.cast_nonneg (α:=ℝ) d]
  · intro k
    have hp : 0<s^k := pow_pos (by linarith) _
    dsimp only
    rw [Nat.cast_add,add_div,div_pow,one_pow,← mul_div_assoc,mul_one]
    exact add_le_add_right ((div_le_iff₀ (sq_pos_of_pos hp)).2 (boundary_le _ _)) _
end ErdosT3.WB
