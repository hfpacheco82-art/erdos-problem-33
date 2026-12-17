import ErdosPeriodicWidth

namespace ErdosT3

open Set Finset
open scoped BigOperators Topology

noncomputable def periodicCount (m : ℕ) (S : Finset (ZMod m)) (L n : ℕ) : ℕ := by
  classical
  exact ∑ j ∈ range n, if ((L+j:ℕ):ZMod m)∈S then 1 else 0

theorem periodic_count_full (m : ℕ) [NeZero m] (S : Finset (ZMod m)) (L : ℕ) :
    periodicCount m S L m=S.card := by
  classical
  let A := (range m).filter (fun j => ((L+j:ℕ):ZMod m)∈S)
  let f := fun j : ℕ => ((L+j:ℕ):ZMod m)
  have HI : Set.InjOn f A := by
    intro i hi j hj h
    change i ∈ A at hi
    change j ∈ A at hj
    have HI := mem_range.mp (mem_filter.mp hi).1
    have HJ := mem_range.mp (mem_filter.mp hj).1
    have HE : (i:ZMod m)=(j:ZMod m) := by
      exact add_left_cancel (by simpa only [f,Nat.cast_add] using h : (L:ZMod m)+(i:ZMod m)=(L:ZMod m)+(j:ZMod m))
    simpa [Nat.mod_eq_of_lt HI,Nat.mod_eq_of_lt HJ] using (ZMod.natCast_eq_natCast_iff' i j m).mp HE
  have E : A.image f=S := by
    ext a
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · intro ha
      let d := a-(L:ZMod m)
      have hd : d.val < m := ZMod.val_lt d
      have hf : f d.val=a := by
        dsimp [f]
        rw [Nat.cast_add,ZMod.natCast_zmod_val]
        dsimp [d]
        abel
      exact mem_image.mpr ⟨d.val,mem_filter.mpr ⟨mem_range.mpr hd,by rwa [← hf] at ha⟩,hf⟩
  have HC := Finset.card_image_of_injOn HI
  rw [E] at HC
  unfold periodicCount
  rw [← Finset.sum_filter]
  exact (by simpa [A] using HC.symm)

theorem periodic_count_add (m : ℕ) (S : Finset (ZMod m)) (L n t : ℕ) :
    periodicCount m S L (n+t)=periodicCount m S L n+periodicCount m S (L+n) t := by
  classical
  unfold periodicCount
  rw [sum_range_add]
  simp only [Nat.add_assoc]

theorem periodic_count_whole_periods (m : ℕ) [NeZero m] (S : Finset (ZMod m))
    (L t : ℕ) : periodicCount m S L (t*m)=t*S.card := by
  induction t with
  | zero => simp [periodicCount]
  | succ k ih =>
    rw [Nat.succ_mul,periodic_count_add,ih,periodic_count_full,Nat.succ_mul]

theorem periodic_count_tail_le (m : ℕ) (S : Finset (ZMod m)) (L n : ℕ) :
    periodicCount m S L n≤ n := by
  classical
  unfold periodicCount
  simpa using sum_le_sum (s:=range n) (fun j _ =>
    show (if ((L+j:ℕ):ZMod m)∈S then (1:ℕ) else 0)≤ 1 by split_ifs <;> omega)

theorem periodic_count_density_error (m : ℕ) [NeZero m] (S : Finset (ZMod m))
    (L n : ℕ) :
    |(periodicCount m S L n:ℝ)-(S.card:ℝ)/m*n| ≤ m := by
  let a := n/m
  let b := n%m
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hB : b < m := Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne m))
  have HE : n=a*m+b := by simpa [a,b,Nat.mul_comm] using (Nat.div_add_mod n m).symm
  have H : periodicCount m S L n=a*S.card+periodicCount m S (L+a*m) b := by
    conv_lhs => rw [HE]
    rw [periodic_count_add,periodic_count_whole_periods]
  have HE' : (n:ℝ)=(a:ℝ)*m+b := by exact_mod_cast HE
  have HC : (S.card:ℝ) ≤ m := by
    exact_mod_cast ((card_le_univ S).trans_eq (ZMod.card m))
  have H₀ : 0 ≤ (S.card:ℝ)/m*b := by positivity
  have H₁ : (S.card:ℝ)/m*b ≤ b := by
    apply (mul_le_mul_of_nonneg_right ((div_le_one₀ hm).mpr HC) (by positivity)).trans_eq (one_mul _)
  have Hr : (periodicCount m S (L+a*m) b:ℝ) ≤ b := by exact_mod_cast periodic_count_tail_le m S (L+a*m) b
  have Hb : (b:ℝ) ≤ m := by exact_mod_cast hB.le
  have EX : (S.card:ℝ)/m*((a:ℝ)*m+b) = (a:ℝ)*S.card+(S.card:ℝ)/m*b := by
    field_simp [hm.ne'] <;> ring
  rw [HE',H,EX]
  push_cast
  exact abs_le.mpr ⟨by linarith only [H₁,Hb,Nat.cast_nonneg (α:=ℝ) (periodicCount m S (L+a*m) b)],
    by linarith only [Hr,Hb,H₀]⟩

end ErdosT3
