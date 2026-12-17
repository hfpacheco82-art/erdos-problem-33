import ErdosModular
import ErdosWidth

namespace ErdosT3

open Set Finset
open scoped BigOperators Topology

def eligibleRoot (m : ℕ) (S : Finset (ZMod m)) (q : ZMod m) (t : ℕ) : Prop :=
  q-(t:ZMod m)^2 ∈ S

def everyRootWindow (m : ℕ) (S Q : Finset (ZMod m)) (g : ℕ) : Prop :=
  ∀ q ∈ Q, ∀ u : ℕ, ∃ t : ℕ, u≤ t ∧ t < u+g ∧ eligibleRoot m S q t

def isolatedPeriodicCover (m : ℕ) (S Q : Finset (ZMod m)) (L D H : ℕ) : Prop :=
  ∀ n : ℕ, L+m^2≤ n → n < L+D+m^2 → (n:ZMod m)∈Q →
    ∃ a t : ℕ, L≤ a ∧ a≤ L+H ∧ (a:ZMod m)∈S ∧ n=a+t^2

theorem periodic_width_upper (m : ℕ) (S Q : Finset (ZMod m)) (g L D : ℕ)
    (hg : 0 < g) (hgₘ : g≤ m) (hgap : everyRootWindow m S Q g) :
    isolatedPeriodicCover m S Q L D (2*g*(Nat.sqrt (D+m^2)+1)) := by
  intro n hn hN hq
  let R := Nat.sqrt (n-L)
  have hM : m≤ R := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
  let u := R+1-g
  obtain ⟨t,hl,hh,ht⟩ := hgap (n:ZMod m) hq u
  have htR : t≤ R := by dsimp [u] at hh; omega
  have htL : R+1≤ t+g := by dsimp [u] at hl; omega
  have Hsq : t^2≤ n-L := by
    refine (Nat.pow_le_pow_left htR 2).trans ?_
    simpa [pow_two,R] using Nat.sqrt_le (n-L)
  let a := n-t^2
  have ha : L≤ a := by dsimp [a]; omega
  have h₀ : n=a+t^2 := by dsimp [a]; omega
  have hres : (a:ZMod m)∈S := by
    have H : (n:ZMod m)=(a:ZMod m)+(t:ZMod m)^2 := by simpa using congrArg (fun x : ℕ => (x:ZMod m)) h₀
    unfold eligibleRoot at ht
    simpa [H] using ht
  have H₀ : n-L < (R+1)^2 := by
    simpa [pow_two,R] using Nat.lt_succ_sqrt (n-L)
  have Hr : R≤ Nat.sqrt (D+m^2) := Nat.sqrt_le_sqrt (by omega)
  have HD : (R+1)^2 ≤ t^2+2*g*(R+1) := by
    have HI : (R+1)^2 ≤ (t+g)*(R+1) := by
      rw [pow_two]; exact Nat.mul_le_mul_right _ htL
    have HJ : t*(R+1)≤ t*(t+g) := Nat.mul_le_mul_left _ htL
    have HK : t*g≤(R+1)*g := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul] at HI
    rw [mul_add] at HJ
    nlinarith only [HI,HJ,HK]
  have HE := Nat.mul_le_mul_left (2*g) (show R+1 ≤ Nat.sqrt (D+m^2)+1 by omega)
  exact ⟨a,t,ha,by dsimp [a]; omega,hres,h₀⟩

/-- Recover any desired residue at most m steps before the half-open end. -/
theorem periodic_residue_below (m B : ℕ) [NeZero m] (q : ZMod m) (hB : m≤ B) :
    ∃ n : ℕ, B-m≤ n ∧ n < B ∧ (n:ZMod m)=q := by
  let d := q-((B-m:ℕ):ZMod m)
  have Hval : d.val < m := ZMod.val_lt d
  refine ⟨B-m+d.val,by omega,by omega,?_⟩
  rw [Nat.cast_add,ZMod.natCast_zmod_val]
  dsimp [d]
  abel

/-- Physical lower width from a forbidden window of length g−1. The
    source proof uses the last occurrence of one gap beneath sqrt(D);
    this version keeps the carry and endpoint inequalities explicit. -/
theorem periodic_width_lower (m : ℕ) [NeZero m] (S Q : Finset (ZMod m)) (g L D H u : ℕ)
    (q : ZMod m) (hq : q∈Q) (hg : 0 < g)
    (hbad : ∀ t : ℕ, u≤ t → t < u+(g-1) → ¬ eligibleRoot m S q t)
    (hsize : u+g+2*m+1 ≤ Nat.sqrt D)
    (hcover : isolatedPeriodicCover m S Q L D H) :
    2*g*Nat.sqrt D ≤ H+m+g^2+2*g*m := by
  let R := Nat.sqrt D
  let v₀ := u+(g-1)
  let j := (R-v₀)/m
  let v := v₀+j*m
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hv₀ : v₀≤R := by dsimp [R,v₀]; omega
  have Hdiv : j*m+(R-v₀)%m=R-v₀ := by
    simpa [j,Nat.mul_comm] using Nat.div_add_mod (R-v₀) m
  have Hmod := Nat.mod_lt (R-v₀) hm
  have Hv : v+(R-v₀)%m=R := by dsimp [v]; omega
  have hv : v≤R := by omega
  have hv₁ : R<v+m := by omega
  have hvM : m+1≤v := by dsimp [R] at hv₁; omega
  have hvG : g≤v := by dsimp [R] at hv₁; omega
  have HV : v^2≤D := (Nat.pow_le_pow_left hv 2).trans (by simpa [R,pow_two] using Nat.sqrt_le D)
  have HV' : m^2+m≤v^2 := by
    have HH := Nat.mul_le_mul hvM hvM
    nlinarith only [HH,hm]
  let B := L+v^2
  obtain ⟨n,hn₀,hn₁,hnres⟩ := periodic_residue_below m B q (by dsimp [B]; omega)
  have hn_min : L+m^2≤ n := by dsimp [B] at hn₀; omega
  have hn_max : n < L+D+m^2 := by dsimp [B] at hn₁; omega
  obtain ⟨a,t,ha₀,ha₁,ha,he⟩ := hcover n hn_min hn_max (by rwa [hnres])
  have htV : t < v := by
    apply Nat.lt_of_not_ge
    intro ht
    have Ht := Nat.pow_le_pow_left ht 2
    dsimp [B] at hn₁
    omega
  have hres : eligibleRoot m S q t := by
    have Ha : (n:ZMod m)=(a:ZMod m)+(t:ZMod m)^2 := by simpa using congrArg (fun x : ℕ => (x:ZMod m)) he
    unfold eligibleRoot
    rw [← hnres,Ha,add_sub_cancel_right]
    exact ha
  have Ht : t≤ v-g := by
    apply Nat.le_of_not_gt
    intro hT
    let x := t-j*m
    have hx : t=x+j*m := by dsimp [x,v,v₀] at *; omega
    have hx₀ : u≤ x := by dsimp [v,v₀] at *; omega
    have hx₁ : x < u+(g-1) := by dsimp [v,v₀] at *; omega
    have He : (x:ZMod m)=(t:ZMod m) := by
      rw [hx,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
    exact (hbad x hx₀ hx₁) (by unfold eligibleRoot; rwa [He])
  have Ht2 := Nat.pow_le_pow_left Ht 2
  have Hg : (v-g)^2+2*g*v=v^2+g^2 := by
    have H : v=v-g+g := by omega
    conv_rhs => rw [H]
    have J : 2*g*v=2*g*(v-g+g) := congrArg (fun x => 2*g*x) H
    rw [J]
    ring
  have HA : 2*g*v≤ H+m+g^2 := by
    dsimp [B] at hn₀
    omega
  have HR' := Nat.mul_le_mul_left (2*g) hv₁.le
  rw [mul_add] at HR'
  change 2*g*R ≤ _
  omega

end ErdosT3
