import ErdosQuantitativeResonance

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def cycleE (x : ℝ) : ℂ := phasor (2*Real.pi*x)

theorem cycleE_add (x y : ℝ) : cycleE (x+y)=cycleE x*cycleE y := by
  unfold cycleE
  rw [mul_add,phasor_add]

theorem cycleE_norm (x : ℝ) : ‖cycleE x‖=1 := phasor_norm _

theorem cycleE_integer (z : ℤ) : cycleE (z:ℝ)=1 :=
  (phasor_eq_one_iff_integer _).2 ⟨z,rfl⟩

theorem cycleE_one (x : ℝ) : cycleE x = 1 ↔ ∃ z : ℤ, x = z :=
  phasor_eq_one_iff_integer _

theorem cycleE_natpow (x : ℝ) (n : ℕ) : cycleE (n*x) = cycleE x ^ n := by
  induction n with
  | zero => simpa only [Nat.cast_zero,Int.cast_zero,zero_mul,pow_zero] using cycleE_integer 0
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,cycleE_add,ih,pow_succ]

theorem cycleE_conj (x : ℝ) : (starRingEnd ℂ) (cycleE x) = cycleE (-x) := by
  unfold cycleE phasor
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

noncomputable def finiteFejer (H : ℕ) (x : ℝ) : ℝ :=
  ‖∑ j ∈ range H, cycleE (j*x)‖^2/H

theorem finite_fejer_nonnegative (H : ℕ) (x : ℝ) : 0 ≤ finiteFejer H x := by
  unfold finiteFejer
  positivity

theorem finite_fejer_expansion (H : ℕ) (x : ℝ) :
    (finiteFejer H x:ℂ)=
      (∑ j ∈ range H, ∑ l ∈ range H, cycleE (((j:ℝ)-l)*x))/H := by
  unfold finiteFejer
  rw [Complex.ofReal_div,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,Finset.sum_mul]
  push_cast
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [cycleE_conj,← cycleE_add]
  congr 1; ring

theorem finite_grid_character_sum (H i j : ℕ) (hi : i < H) (hj : j < H) :
    (∑ t ∈ range H, cycleE (-(t:ℝ)*((i:ℝ)-j)/H)) = if i=j then (H:ℂ) else 0 := by
  have hH : (0:ℝ) < H := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    simp only [sub_self,mul_zero,zero_div]
    have H0 : cycleE 0 = 1 := by simpa only [Int.cast_zero] using cycleE_integer 0
    simp [H0]
  · rw [if_neg hij]
    let r := -((i:ℝ)-j)/(H:ℝ)
    have E (t : ℕ) : -(t:ℝ)*((i:ℝ)-j)/H = t*r := by dsimp [r]; ring
    simp only [E,cycleE_natpow]
    have hne : cycleE r ≠ 1 := by
      intro he
      obtain ⟨z,hz⟩ := (cycleE_one _).1 he
      have hh₁ : (i:ℝ)<H := by exact_mod_cast hi
      have hh₂ : (j:ℝ)<H := by exact_mod_cast hj
      have h₀ : (-1:ℝ) < r := (lt_div_iff₀ hH).2 (by
        linarith [Nat.cast_nonneg (α:=ℝ) j])
      have h₁ : r < 1 := (div_lt_iff₀ hH).2 (by linarith [Nat.cast_nonneg (α:=ℝ) i])
      rw [hz] at h₀ h₁
      have hz₀ : (-1:ℤ) < z := by exact_mod_cast h₀
      have hz₁ : z < (1:ℤ) := by exact_mod_cast h₁
      have hZ : z=0 := by omega
      rw [hZ,Int.cast_zero] at hz
      have hE := (div_eq_zero_iff).1 hz
      have hE' := hE.resolve_right hH.ne'
      apply hij
      exact_mod_cast (show (i:ℝ)=j by linarith)
    rw [geom_sum_eq hne,← cycleE_natpow]
    have HE : (H:ℝ)*r = ((j:ℤ)-(i:ℤ):ℤ) := by
      dsimp [r]
      push_cast
      field_simp [hH.ne']
    rw [HE,cycleE_integer,sub_self,zero_div]

/-- The uniform finite grid averages the kernel exactly, at every translate. -/
theorem finite_fejer_grid_mass (H : ℕ) (hH : 0 < H) (x : ℝ) :
    ∑ t ∈ range H, finiteFejer H (x-(t:ℝ)/H) = H := by
  have hHc : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  suffices HE : (∑ t ∈ range H, (finiteFejer H (x-(t:ℝ)/H):ℂ)) = H by
    exact_mod_cast (show ((↑(∑ t ∈ range H, finiteFejer H (x-(t:ℝ)/H)) : ℂ)=(H:ℂ)) by
      rw [Complex.ofReal_sum]
      exact HE)
  simp only [finite_fejer_expansion,← Finset.sum_div]
  apply (div_eq_iff hHc).2
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range H, ∑ l ∈ range H, ∑ t ∈ range H,
        cycleE (((j:ℝ)-l)*(x-(t:ℝ)/H)) := by
      apply sum_congr rfl
      intro j hj
      exact sum_comm
    _ = ∑ j ∈ range H, ∑ l ∈ range H, cycleE (((j:ℝ)-l)*x) *
        (if j=l then (H:ℂ) else 0) := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro l hl
      rw [← finite_grid_character_sum H j l (mem_range.mp hj) (mem_range.mp hl),mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [← cycleE_add]
      congr 1; ring
    _ = _ := by
      have E (j : ℕ) (hj : j ∈ range H) :
          (∑ l ∈ range H, cycleE (((j:ℝ)-l)*x)*(if j=l then (H:ℂ) else 0)) = H := by
        rw [sum_eq_single j]
        · simp only [if_pos rfl,sub_self,zero_mul]
          rw [show cycleE 0=1 by simpa only [Int.cast_zero] using cycleE_integer 0,one_mul]
          simp
        · intro l hl hne
          simp [Ne.symm hne]
        · exact fun h => (h hj).elim
      rw [sum_congr rfl E]
      simp [nsmul_eq_mul]

theorem finite_fejer_tail (H : ℕ) (hH : 0 < H) (x σ : ℝ) (hσ : 0 < σ)
    (hgap : 4*σ ≤ ‖1-cycleE x‖) :
    finiteFejer H x ≤ 1/(4*(H:ℝ)*σ^2) := by
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  let z := cycleE x
  have HE : (∑ j ∈ range H, cycleE (j*x))*(1-z)=1-z^H := by
    simp only [cycleE_natpow]
    have K := geom_sum_mul z H
    linear_combination -K
  have HB : ‖∑ j ∈ range H, cycleE (j*x)‖ * (4*σ) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left hgap (norm_nonneg _)).trans
    rw [← norm_mul,HE]
    exact (norm_sub_le _ _).trans_eq (by simp [z,cycleE_norm,norm_pow]; norm_num)
  have HB' : ‖∑ j ∈ range H, cycleE (j*x)‖ ≤ 1/(2*σ) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith only [HB,show ‖∑ j ∈ range H, cycleE (j*x)‖ * (4*σ)=
      2*(‖∑ j ∈ range H, cycleE (j*x)‖ * (2*σ)) by ring]
  unfold finiteFejer
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) HB' 2) hH'.le).trans_eq
  field_simp [hH'.ne',hσ.ne']
  <;> ring


theorem finite_fejer_sample_bound (H N : ℕ) (hH : 0 < H) (f : ℕ → ℝ)
    (x E : ℝ) (hE : 0 ≤ E)
    (hf : ∀ h : ℕ, 0 < h → h < H → ‖∑ j ∈ range N, cycleE (h*f j)‖ ≤ E) :
    ∑ i ∈ range N, finiteFejer H (f i-x) ≤ N+(H:ℝ)*E := by
  classical
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  let S := fun j l : ℕ => ∑ i ∈ range N, cycleE (((j:ℝ)-l)*(f i-x))
  have HE (j l : ℕ) (hj : j < H) (hl : l < H) (hne : j ≠ l) : ‖S j l‖ ≤ E := by
    have H₁ (n : ℕ) (hn : 0 < n) (hnH : n < H) :
        ‖∑ i ∈ range N, cycleE ((n:ℝ)*(f i-x))‖ ≤ E := by
      have HE₀ : (∑ i ∈ range N, cycleE ((n:ℝ)*(f i-x))) =
          cycleE (-(n:ℝ)*x)*(∑ i ∈ range N, cycleE (n*f i)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [← cycleE_add]
        congr 1; ring
      rw [HE₀,norm_mul,cycleE_norm,one_mul]
      exact hf n hn hnH
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have HE₁ : S j l = (starRingEnd ℂ) (∑ i ∈ range N, cycleE (((l-j:ℕ):ℝ)*(f i-x))) := by
        rw [map_sum]
        unfold S
        apply sum_congr rfl
        intro i hi
        rw [cycleE_conj,Nat.cast_sub hlt.le]
        congr 1; ring
      rw [HE₁,Complex.norm_conj]
      exact H₁ _ (by omega) (by omega)
    · have HE₁ : S j l = ∑ i ∈ range N, cycleE (((j-l:ℕ):ℝ)*(f i-x)) := by
        unfold S
        rw [Nat.cast_sub hlt.le]
      rw [HE₁]
      exact H₁ _ (by omega) (by omega)
  have HD (j : ℕ) : ‖S j j‖ = N := by
    have H0 : cycleE 0=1 := by simpa only [Int.cast_zero] using cycleE_integer 0
    simp [S,H0]
  have HS (j : ℕ) (hj : j ∈ range H) : ∑ l ∈ range H, ‖S j l‖ ≤ (N:ℝ)+(H:ℝ)*E := by
    rw [← sum_erase_add _ _ hj,HD]
    have Hs := sum_le_sum (s:=(range H).erase j) (fun l hl =>
      HE j l (mem_range.mp hj) (mem_range.mp (mem_erase.mp hl).2) (Ne.symm (mem_erase.mp hl).1))
    have HB : (((range H).erase j).card:ℝ) ≤ H := by
      have HH := card_le_card (erase_subset j (range H))
      rw [card_range] at HH
      exact_mod_cast HH
    rw [sum_const,nsmul_eq_mul] at Hs
    linarith only [Hs,mul_le_mul_of_nonneg_right HB hE]
  have HN : ‖∑ j ∈ range H, ∑ l ∈ range H, S j l‖ ≤ (H:ℝ)*((N:ℝ)+(H:ℝ)*E) := by
    apply (norm_sum_le _ _).trans
    have Hs := sum_le_sum (s:=range H) (fun j hj => (norm_sum_le _ _).trans (HS j hj))
    simpa only [sum_const,card_range,nsmul_eq_mul] using Hs
  have Hc : (↑(∑ i ∈ range N, finiteFejer H (f i-x) : ℝ):ℂ) =
      (∑ j ∈ range H, ∑ l ∈ range H, S j l)/(H:ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [finite_fejer_expansion,← Finset.sum_div]
    apply congrArg (fun z : ℂ => z/(H:ℂ))
    let P := fun i j l : ℕ => cycleE (((j:ℝ)-l)*(f i-x))
    change (∑ i ∈ range N, ∑ j ∈ range H, ∑ l ∈ range H, P i j l) =
      ∑ j ∈ range H, ∑ l ∈ range H, ∑ i ∈ range N, P i j l
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    exact sum_comm
  have HC := congrArg norm Hc
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => finite_fejer_nonnegative _ _),
    norm_div,Complex.norm_natCast] at HC
  rw [HC]
  exact (div_le_iff₀ hH').2 (HN.trans_eq (mul_comm _ _))


noncomputable def expandedArcGrid (H : ℕ) (p σ : ℝ) : Finset ℕ := by
  classical
  exact (range H).filter (fun j => (j:ℝ)/H < p+σ ∨ 1-σ ≤ (j:ℝ)/H)

theorem expanded_arc_grid_card (H : ℕ) (hH : 0 < H) (p σ : ℝ)
    (hp : 0 ≤ p) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ((expandedArcGrid H p σ).card:ℝ) ≤ (H:ℝ)*(p+2*σ)+2 := by
  classical
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  let g := fun j : ℕ => 0+j*(1/(H:ℝ))
  have hg (j : ℕ) : g j=(j:ℝ)/H := by dsimp [g]; ring
  let A := meshSlice H g 0 (p+σ)
  let B := meshSlice H g (1-σ) 1
  have HE : expandedArcGrid H p σ = A ∪ B := by
    ext j
    simp only [expandedArcGrid,mem_filter,Finset.mem_range,Finset.mem_union, A,B,mem_meshSlice,hg]
    constructor
    · rintro ⟨hj,h|h⟩
      · exact Or.inl ⟨hj,by positivity,h⟩
      · exact Or.inr ⟨hj,h,(div_lt_iff₀ hH').2 (by simpa using (show (j:ℝ)<H by exact_mod_cast hj))⟩
    · rintro (⟨hj,_,h⟩|⟨hj,h,_⟩)
      · exact ⟨hj,Or.inl h⟩
      · exact ⟨hj,Or.inr h⟩
  have HA := affine_mesh_card_bound H 0 (1/(H:ℝ)) 0 (p+σ) (by positivity) (by positivity)
  have HB := affine_mesh_card_bound H 0 (1/(H:ℝ)) (1-σ) 1 (by positivity) (by linarith)
  have HC : ((expandedArcGrid H p σ).card:ℝ) ≤ (A.card:ℝ)+B.card := by
    rw [HE]
    exact_mod_cast Finset.card_union_le A B
  apply HC.trans
  change (A.card:ℝ)*(1/(H:ℝ)) ≤ p+σ-0+1/H at HA
  change (B.card:ℝ)*(1/(H:ℝ)) ≤ 1-(1-σ)+1/H at HB
  have HR : ((A.card:ℝ)+B.card)/(H:ℝ) ≤ p+2*σ+2/H := by
    rw [add_div,div_eq_mul_inv,div_eq_mul_inv,← one_div,show 2/(H:ℝ)=2*(1/(H:ℝ)) by ring]
    linarith only [HA,HB]
  have HH := (div_le_iff₀ hH').mp (show ((A.card:ℝ)+B.card)/(H:ℝ) ≤ _ from HR)
  apply HH.trans_eq
  field_simp [hH'.ne']
  <;> ring

theorem finite_grid_arc_cover (H : ℕ) (hH : 0 < H) (x p σ : ℝ)
    (hσ : 0 < σ) (hx : Int.fract x < p) :
    (H:ℝ)*(1-1/(4*(H:ℝ)*σ^2)) ≤
      ∑ j ∈ expandedArcGrid H p σ, finiteFejer H (x-(j:ℝ)/H) := by
  classical
  let S := expandedArcGrid H p σ
  have hS : S ⊆ range H := filter_subset _ _
  let f := fun j => finiteFejer H (x-(j:ℝ)/H)
  let τ := 1/(4*(H:ℝ)*σ^2)
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have HE (j : ℕ) (hj : j ∈ (range H)\S) : f j ≤ τ := by
    have HN := (Finset.mem_sdiff.mp hj).1
    have hh := (Finset.mem_sdiff.mp hj).2
    have Hout : p+σ ≤ (j:ℝ)/H ∧ (j:ℝ)/H < 1-σ := by
      change j ∉ (range H).filter _ at hh
      simp only [mem_filter,HN,true_and,not_or,not_lt,not_le] at hh
      exact hh
    have E₀ : ((⌊x⌋-1:ℤ):ℝ)+σ ≤ x-(j:ℝ)/H := by
      have hh := Int.fract_nonneg x
      rw [Int.fract] at hh
      push_cast
      linarith [Hout.2]
    have E₁ : x-(j:ℝ)/H ≤ ((⌊x⌋-1:ℤ):ℝ)+1-σ := by
      rw [Int.fract] at hx
      push_cast
      linarith [Hout.1]
    exact finite_fejer_tail H hH _ σ hσ (integer_cell_phasor_gap _ σ (⌊x⌋-1) hσ.le E₀ E₁)
  have Hsum := sum_le_sum (s:=(range H)\S) HE
  rw [sum_const,nsmul_eq_mul] at Hsum
  have hc : (((Finset.range H)\S).card:ℝ) ≤ H := by
    have HE := card_le_card (Finset.sdiff_subset : (range H)\S ⊆ range H)
    rw [card_range] at HE
    exact_mod_cast HE
  have HH := Hsum.trans (mul_le_mul_of_nonneg_right hc hτ)
  have HS : (∑ j ∈ (Finset.range H) \ S, f j) + (∑ j ∈ S, f j) =
      ∑ j ∈ Finset.range H, f j := Finset.sum_sdiff hS
  have HM : ∑ j ∈ range H, f j = H := finite_fejer_grid_mass H hH x
  rw [HM] at HS
  change (H:ℝ)*(1-τ) ≤ ∑ j ∈ S, f j
  linarith only [HS,HH]

/-- A finite-grid upper bound for visits to the arc [0,p).
    No integration, infinite Fourier reconstruction or posterior
    distribution assumption is used. -/
theorem finite_fejer_arc_upper (H N : ℕ) (hH : 0 < H) (f : ℕ → ℝ)
    (p σ E : ℝ) (hp : 0 ≤ p) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hE : 0 ≤ E)
    (hf : ∀ h : ℕ, 0 < h → h < H → ‖∑ j ∈ range N, cycleE (h*f j)‖ ≤ E) :
    ((((range N).filter (fun i => Int.fract (f i) < p)).card):ℝ)*
      (1-1/(4*(H:ℝ)*σ^2)) ≤
      (p+2*σ+2/(H:ℝ))*((N:ℝ)+(H:ℝ)*E) := by
  classical
  let A := (range N).filter (fun i => Int.fract (f i) < p)
  let S := expandedArcGrid H p σ
  let τ := 1/(4*(H:ℝ)*σ^2)
  let F := fun (i j : ℕ) => finiteFejer H (f i-(j:ℝ)/H)
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have Hlow : (A.card:ℝ)*((H:ℝ)*(1-τ)) ≤ ∑ i ∈ A, ∑ j ∈ S, F i j := by
    have H := sum_le_sum (s:=A) fun i hi => finite_grid_arc_cover H hH (f i) p σ hσ (mem_filter.mp hi).2
    simpa only [sum_const,nsmul_eq_mul] using H
  have HX (j : ℕ) (hj : j ∈ S) : ∑ i ∈ A, F i j ≤ (N:ℝ)+(H:ℝ)*E := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => finite_fejer_nonnegative _ _)).trans
    exact finite_fejer_sample_bound H N hH f ((j:ℝ)/H) E hE hf
  have HU : (∑ i ∈ A, ∑ j ∈ S, F i j) ≤ (S.card:ℝ)*((N:ℝ)+(H:ℝ)*E) := by
    rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum HX
  have HC : (S.card:ℝ) ≤ (H:ℝ)*(p+2*σ+2/(H:ℝ)) := by
    refine (expanded_arc_grid_card H hH p σ hp hσ hσ').trans_eq ?_
    field_simp [hH'.ne']
    <;> ring
  change (A.card:ℝ)*(1-τ) ≤ _
  apply le_of_mul_le_mul_left _ hH'
  calc
    (H:ℝ)*((A.card:ℝ)*(1-τ)) = (A.card:ℝ)*((H:ℝ)*(1-τ)) := by ring
    _ ≤ (S.card:ℝ)*((N:ℝ)+(H:ℝ)*E) := Hlow.trans HU
    _ ≤ ((H:ℝ)*(p+2*σ+2/(H:ℝ)))*((N:ℝ)+(H:ℝ)*E) :=
      mul_le_mul_of_nonneg_right HC (by positivity)
    _ = _ := by ring

end ErdosT3
