import SquareTheorem
namespace SquareResidual
noncomputable section
open Finset

lemma jump_two (s : ℝ) (hs : 4/3≤s) (k : ℕ) : b s k+2≤b s (k+2) := by
  have H := pow_le_pow_left₀ (show 0≤(4/3:ℝ) by norm_num) hs 4
  norm_num at H
  have J : 3≤s^4 := by linarith
  have P := pow2_ge_one s (by linarith) k
  apply Nat.le_floor
  push_cast
  have E : (s^(k+2))^2 = (s^k)^2*s^4 := by rw [pow_add]; ring
  rw [E]
  nlinarith [low_b s k,mul_nonneg (sq_nonneg (s^k)) (sub_nonneg.mpr J)]

lemma fill_pos (M p : ℕ) (hp : p≤1) :
    ∀ j, 1≤j → j≤M → ∀ x, 1+p≤x → x<j*(j+p)+2*M →
      ∃ t i : ℕ, 1≤t ∧ t≤j ∧ i<2*M ∧ x=t*(t+p)+i := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj hjM x hx hmax
    by_cases h : j=0
    · subst j
      refine ⟨1,x-(1+p),le_rfl,le_rfl,?_,by omega⟩
      simp only [zero_add,one_mul] at hmax
      omega
    · have hJ : 1≤j := by omega
      by_cases h : x<j*(j+p)+2*M
      · obtain ⟨t,i,ht,htj,hi,he⟩:=ih hJ (by omega) x hx h
        exact ⟨t,i,ht,by omega,hi,he⟩
      · have step : (j+1)*(j+1+p)=j*(j+p)+(2*j+1+p) := by ring
        rw [step] at hmax
        have hn : (j+1)*(j+1+p)≤x := by rw [step]; omega
        refine ⟨j+1,x-(j+1)*(j+1+p),by omega,le_rfl,?_,by omega⟩
        rw [step]; omega

theorem covers_eventually_positive (s : ℝ) (hs : 4/3≤s) (h1 : b s 1=1) :
    ∃ B : ℕ, ∀ n≥B, ∃ a v : ℕ, 0<a ∧ 0<v ∧ A s a ∧ n=a+v^2 := by
  refine ⟨4*(max (b s 2) (b s 3)),?_⟩
  intro n hn
  let z := n/4
  let r := n%4
  let p := r%2
  let c := r/2
  have hc : c≤1 := by unfold c r; omega
  have hp : p≤1 := by unfold p; omega
  have hz2 : b s 2≤z := by
    have H := le_max_left (b s 2) (b s 3)
    unfold z
    omega
  have hz3 : b s 3≤z := by
    have H := le_max_right (b s 2) (b s 3)
    unfold z
    omega
  have hz : 1≤z := (b_ge_one s (by linarith) 2).trans hz2
  obtain ⟨k,hk,hlo,hhi⟩:=scale_exists s hs h1 c z hc hz
  have hK : 2≤k := by
    by_contra! h
    have E : k=0 ∨ k=1 := by omega
    rcases E with H|H <;> rw [H] at hhi <;> norm_num at hhi <;> omega
  have E : ∃ j, j%2=c ∧ b s j≤z ∧ 1+p≤z-b s j ∧
      z-b s j < T s j*(T s j+p)+2*T s j := by
    by_cases H : 1+p≤z-b s k
    · refine ⟨k,hk,hlo,H,?_⟩
      have hb := Tsq s k
      have ht : (T s k)^2≤T s k*(T s k+p) := by rw [pow_two]; gcongr; omega
      omega
    · let j := k-2
      have hjk : j+2=k := by unfold j; omega
      have hb := jump_two s hs j
      have hTs := Tsq s j
      rw [hjk] at hb hTs
      have hjc : j%2=c := by unfold j; omega
      have hw : 1≤T s j := by
        have hw := wpos s hs j
        unfold w at hw
        omega
      have ht : (T s j)^2≤T s j*(T s j+p) := by rw [pow_two]; gcongr; omega
      exact ⟨j,hjc,by omega,by omega,by omega⟩
  obtain ⟨j,hj,hjl,hjp,hjx⟩:=E
  have hw : 1≤T s j := by have H := wpos s hs j; unfold w at H; omega
  obtain ⟨t,i,ht,_,hi,he⟩ := fill_pos (T s j) p hp (T s j) hw le_rfl _ hjp hjx
  have ha : A s (lo s j+4*i) := Or.inr (Or.inr ⟨j,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩⟩)
  refine ⟨lo s j+4*i,2*t+p,positive_member s hs ha,by omega,ha,?_⟩
  have nsplit : n=4*z+2*c+p := by unfold z c p r; omega
  have hP : p=0 ∨ p=1 := by omega
  have hz' : z=b s j+t*(t+p)+i := by omega
  have Eq : (2*t+p)^2=4*(t*(t+p))+p := by
    rcases hP with H|H <;> rw [H] <;> ring
  rw [nsplit,hz',Eq]
  unfold lo
  rw [hj]
  omega

theorem positive_squares_4_3 :
    ∃ B : ℕ, ∀ n≥B, ∃ a v : ℕ, 0<a ∧ 0<v ∧ A (4/3) a ∧ n=a+v^2 :=
  covers_eventually_positive _ (by norm_num) b1_4_3
theorem positive_squares_27_20 :
    ∃ B : ℕ, ∀ n≥B, ∃ a v : ℕ, 0<a ∧ 0<v ∧ A (27/20) a ∧ n=a+v^2 :=
  covers_eventually_positive _ (by norm_num) b1_27_20

#print axioms positive_squares_4_3
#print axioms positive_squares_27_20
end
end SquareResidual
