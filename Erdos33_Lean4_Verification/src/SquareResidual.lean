import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

namespace SquareResidual
noncomputable section
open scoped BigOperators
open Filter Finset

def b (s : ℝ) (k : ℕ) : ℕ := ⌊(s^k)^2⌋₊
def T (s : ℝ) (k : ℕ) : ℕ := ⌈Real.sqrt (b s (k+2) - b s k : ℕ)⌉₊
def w (s : ℝ) (k : ℕ) : ℕ := 2*T s k
def lo (s : ℝ) (k : ℕ) : ℕ := 4*b s k + 2*(k%2)
def hi (s : ℝ) (k : ℕ) : ℕ := lo s k + 4*(w s k-1)
def block (s : ℝ) (k : ℕ) : Finset ℕ := (range (w s k)).image (fun i => lo s k+4*i)
def A (s : ℝ) (n : ℕ) : Prop := n=1 ∨ n=2 ∨ ∃ k, n∈block s k

lemma low_b (s : ℝ) (k : ℕ) : (b s k:ℝ) ≤ (s^k)^2 := Nat.floor_le (sq_nonneg _)
lemma high_b (s : ℝ) (k : ℕ) : (s^k)^2 < (b s k:ℝ)+1 := Nat.lt_floor_add_one _
lemma pow2_ge_one (s : ℝ) (hs : 1≤s) (k : ℕ) : 1≤(s^k)^2 := by
  have P := one_le_pow₀ hs (n:=k)
  nlinarith
lemma b_ge_one (s : ℝ) (hs : 1≤s) (k : ℕ) : 1≤b s k := by
  exact Nat.le_floor (by simpa using pow2_ge_one s hs k)

lemma b_jump (s : ℝ) (hs : 4/3≤s) (k : ℕ) : b s k < b s (k+2) := by
  have h1 : 1≤s := by linarith
  have hz : 2≤s^4 := by
    have H := pow_le_pow_left₀ (show 0≤(4/3:ℝ) by norm_num) hs 4
    norm_num at H
    linarith
  have hP := pow2_ge_one s h1 k
  have he : (s^(k+2))^2 = (s^k)^2*s^4 := by rw [pow_add]; ring
  have hh : (s^k)^2+1 ≤ (s^(k+2))^2 := by
    rw [he]
    nlinarith [mul_nonneg (show 0≤(s^k)^2 by positivity) (show 0≤s^4-2 by linarith)]
  have H : b s k+1≤b s (k+2) := by
    apply Nat.le_floor
    push_cast
    linarith [low_b s k]
  omega

lemma scale_exists (s : ℝ) (hs : 4/3≤s) (h1 : b s 1=1) (p z : ℕ)
    (hp : p≤1) (hz : 1≤z) :
    ∃ k, k%2=p ∧ b s k≤z ∧ z<b s (k+2) := by
  have hb0 : b s 0=1 := by norm_num [b]
  have hbase : b s p=1 := by
    have H : p=0 ∨ p=1 := by omega
    rcases H with rfl|rfl <;> assumption
  have hg (j : ℕ) : j+1≤b s (2*j+p) := by
    induction j with
    | zero => simpa [hbase]
    | succ j ih =>
        have H := b_jump s hs (2*j+p)
        have E : 2*(j+1)+p=2*j+p+2 := by omega
        rw [E]
        omega
  have P : ∃ j, z<b s (2*j+p) := ⟨z,by have := hg z; omega⟩
  let j := Nat.find P
  have hj : z<b s (2*j+p) := Nat.find_spec P
  have hj0 : 0<j := by
    by_contra! h
    have E : j=0 := by omega
    rw [E, mul_zero,zero_add,hbase] at hj
    omega
  let k := 2*(j-1)+p
  refine ⟨k,by unfold k; omega,?_,?_⟩
  · by_contra! h
    have H := Nat.find_min' P (show z<b s (2*(j-1)+p) from h)
    change j≤j-1 at H
    omega
  · have E : k+2=2*j+p := by unfold k; omega
    rwa [E]

lemma Tsq (s : ℝ) (k : ℕ) : b s (k+2)-b s k ≤ (T s k)^2 := by
  have ht : Real.sqrt (b s (k+2)-b s k : ℕ)≤(T s k:ℝ) := Nat.le_ceil _
  have hx : (Real.sqrt (b s (k+2)-b s k : ℕ))^2 =
      (b s (k+2)-b s k : ℕ) := Real.sq_sqrt (by positivity)
  have h : ((b s (k+2)-b s k : ℕ):ℝ) ≤ (T s k:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht)
      (show 0≤(T s k:ℝ)+Real.sqrt (b s (k+2)-b s k : ℕ) by positivity)]
  exact_mod_cast h

lemma wpos (s : ℝ) (hs : 4/3≤s) (k : ℕ) : 0<w s k := by
  have ht := Tsq s k
  have hj := b_jump s hs k
  unfold w
  by_contra! H
  have E : T s k=0 := by omega
  rw [E,zero_pow (by decide : (2:ℕ)≠0)] at ht
  omega

lemma fill (M p : ℕ) (hM : 0<M) (hp : p≤1) :
    ∀ j≤M, ∀ x<j*(j+p)+2*M, ∃ t i : ℕ, t≤j ∧ i<2*M ∧ x=t*(t+p)+i := by
  intro j
  induction j with
  | zero =>
    intro hj x hx
    refine ⟨0,x,le_rfl,by simpa using hx,by simp⟩
  | succ j ih =>
    intro hj x hx
    by_cases h : x<j*(j+p)+2*M
    · obtain ⟨t,i,ht,hi,hx'⟩:=ih (by omega) x h
      exact ⟨t,i,by omega,hi,hx'⟩
    · have hstep : (j+1)*(j+1+p)=j*(j+p)+(2*j+1+p) := by ring
      rw [hstep] at hx
      have hb : (j+1)*(j+1+p)≤x := by rw [hstep]; omega
      refine ⟨j+1,x-(j+1)*(j+1+p),le_rfl,?_,by omega⟩
      rw [hstep]; omega

theorem covers (s : ℝ) (hs : 4/3≤s) (h1 : b s 1=1) (n : ℕ) (hn : 0<n) :
    ∃ a v : ℕ, A s a ∧ n=a+v^2 := by
  by_cases hh : n<4
  · have H : n=1 ∨ n=2 ∨ n=3 := by omega
    rcases H with rfl|rfl|rfl
    · exact ⟨1,0,Or.inl rfl,by decide⟩
    · exact ⟨2,0,Or.inr (Or.inl rfl),by decide⟩
    · exact ⟨2,1,Or.inr (Or.inl rfl),by decide⟩
  · let z := n/4
    let r := n%4
    let p := r%2
    let c := r/2
    have hc : c≤1 := by unfold c r; omega
    have hp : p≤1 := by unfold p; omega
    have hz : 1≤z := by unfold z; omega
    obtain ⟨k,hk,hlo,hhi⟩:=scale_exists s hs h1 c z hc hz
    let M := T s k
    have hM : 0<M := by have H := wpos s hs k; unfold w at H; omega
    have hd : b s (k+2)-b s k≤M^2 := Tsq s k
    have H : z-b s k<M*(M+p)+2*M := by
      have E : M^2≤M*(M+p) := by rw [pow_two]; gcongr; omega
      omega
    obtain ⟨t,i,_,hi,he⟩ := fill M p hM hp M (le_refl M) _ H
    refine ⟨lo s k+4*i,2*t+p,Or.inr (Or.inr ⟨k,?_⟩),?_⟩
    · exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
    · have nsplit : n=4*z+2*c+p := by unfold z c p r; omega
      have ht : p=0 ∨ p=1 := by omega
      have hz' : z=b s k+t*(t+p)+i := by omega
      have E : (2*t+p)^2=4*(t*(t+p))+p := by
        rcases ht with H|H <;> rw [H] <;> ring
      rw [nsplit,hz',E]
      unfold lo
      rw [hk]
      omega

lemma b1_4_3 : b (4/3) 1=1 := by
  apply Nat.floor_eq_iff (by positivity) |>.2
  norm_num
lemma b1_27_20 : b (27/20) 1=1 := by
  apply Nat.floor_eq_iff (by positivity) |>.2
  norm_num

theorem covers_4_3 (n : ℕ) (hn : 0<n) :
    ∃ a v : ℕ, A (4/3) a ∧ n=a+v^2 := covers _ (by norm_num) b1_4_3 n hn
theorem covers_27_20 (n : ℕ) (hn : 0<n) :
    ∃ a v : ℕ, A (27/20) a ∧ n=a+v^2 := covers _ (by norm_num) b1_27_20 n hn

#print axioms covers_4_3
#print axioms covers_27_20
end
end SquareResidual
