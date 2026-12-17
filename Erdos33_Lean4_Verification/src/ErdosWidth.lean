import ErdosE01

namespace ErdosT3

def exactWidth (d : ℕ) : ℕ :=
  if d = 0 then 0 else
    let T := Nat.sqrt (d-1)+1
    if d=T*T then 2*T-1 else if d ≤ T*T-T-1 then 2*T-3 else 2*T-2

theorem exact_width_all (d : ℕ) :
    Both (exactWidth d) d ∧ ∀ v < exactWidth d, ¬Both v d := by
  by_cases hd0 : d=0
  · subst d
    simp [exactWidth, Both, Prefix]
  by_cases hd1 : d=1
  · subst d
    simpa [exactWidth, show ∀ v : ℕ, v < 1 ↔ v = 0 by omega] using minimum_width_one
  have hd : 1 < d := by omega
  let k := Nat.sqrt (d-1)
  have hk : 0 < k := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨h,hh⟩ : ∃ h, k=h+1 := ⟨k-1, by omega⟩
  have l := Nat.sqrt_le (d-1)
  have u := Nat.lt_succ_sqrt (d-1)
  change k*k ≤ d-1 at l
  change d-1 < (k+1)*(k+1) at u
  rw [hh] at l u
  have l' : (h+1)*(h+1) < d := by omega
  have u' : d ≤ (h+2)*(h+2) := by
    change d - 1 < (h+2)*(h+2) at u
    omega
  have v := minimum_width h d l' u'
  have hs : Nat.sqrt (d-1)+1 = h+2 := congrArg (· + 1) hh
  have E : (h+2)*(h+2)-(h+2)-1 = (h+1)*(h+2)-1 := by
    have H : (h+2)*(h+2) = (h+1)*(h+2)+(h+2) := by ring
    omega
  have Es : exactWidth d = minWidth h d := by
    unfold exactWidth minWidth
    simp only [if_neg hd0,hs,E]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  simpa only [Es] using v

theorem positive_prefix (w j x : ℕ) (hgap : 2*j+2 ≤ w+1)
    (hx : 0<x) (hupper : x ≤ j*(j+2)+w) :
    ∃ t i : ℕ, 0<t ∧ i<w ∧ x=t^2+i := by
  obtain ⟨t,i,hi,ht⟩ := prefix_fill w 2 j hgap (x-1) (by omega)
  refine ⟨t+1,i,by omega,hi,?_⟩
  have he : (t+1)^2=t*(t+2)+1 := by ring
  omega

/-- Sufficient positive-square coverage including the first target of the
    next block in the even-root class. The odd-root class is already positive. -/
theorem safe_odd_width_boundary (h d : ℕ) (hd : d ≤ (h+1)*(h+1)) :
    (∀ x : ℕ, 0<x → x≤d → ∃ t i : ℕ, 0<t ∧ i<2*h+1 ∧ x=t^2+i) ∧
    Prefix (2*h+1) 1 d := by
  have hD : (h+1)*(h+1)=h*(h+2)+1 := by ring
  have hD' : (h+1)*(h+1) ≤ h*(h+1)+2*h+1 := by
    have H : (h+1)*(h+1)=h*(h+1)+h+1 := by ring
    omega
  exact ⟨fun x hx hu => positive_prefix (2*h+1) h x (by omega) hx (by omega),
    ((both_odd h d).2 (hd.trans hD')).2⟩

#print axioms exact_width_all
#print axioms positive_prefix
#print axioms safe_odd_width_boundary
end ErdosT3
