import ErdosQuantitativeResonance

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

private theorem mesh_slice_add_adjacent (N : ℕ) (g : ℕ → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (F : ℕ → ℂ) :
    (∑ i ∈ meshSlice N g a c, F i) =
      (∑ i ∈ meshSlice N g a b, F i) + ∑ i ∈ meshSlice N g b c, F i := by
  classical
  have E : meshSlice N g a c = meshSlice N g a b ∪ meshSlice N g b c := by
    ext i
    simp only [Finset.mem_union,mem_meshSlice]
    constructor
    · rintro ⟨hn,ha,hc⟩
      rcases lt_or_ge (g i) b with h|h
      · exact Or.inl ⟨hn,ha,h⟩
      · exact Or.inr ⟨hn,h,hc⟩
    · rintro (⟨hn,ha,hb⟩|⟨hn,hb,hc⟩)
      · exact ⟨hn,ha,hb.trans_le hbc⟩
      · exact ⟨hn,hab.trans hb,hc⟩
  rw [E,Finset.sum_union]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (not_le_of_gt (mem_meshSlice.mp hi).2.2) (mem_meshSlice.mp hj).2.1

theorem good_integer_cell_phasor_bound (f : ℕ → ℝ) (N : ℕ) (ρ : ℝ) (z : ℤ)
    (hρ : 0 < ρ)
    (hmono : MonotoneOn (fun i => f (i+1)-f i) (Set.Iic N)) :
    ‖∑ i ∈ meshSlice N (fun i => f (i+1)-f i) ((z:ℝ)+ρ) ((z:ℝ)+1-ρ),
      phasor (2*Real.pi*f i)‖ ≤ 2*(4*ρ)⁻¹ + 2*Real.pi/(4*ρ)^2 := by
  let d := fun i => f (i+1)-f i
  let S := meshSlice N d ((z:ℝ)+ρ) ((z:ℝ)+1-ρ)
  by_cases H : S.Nonempty
  · let l := S.min' H
    let r := S.max' H
    have hl := mem_meshSlice.mp (S.min'_mem H)
    have hr := mem_meshSlice.mp (S.max'_mem H)
    have hlr : l ≤ r := S.min'_le _ (S.max'_mem H)
    have HE : S = Finset.Ico l (r+1) := by
      ext j
      rw [Finset.mem_Ico]
      constructor
      · intro hj
        exact ⟨S.min'_le j hj,by have := S.le_max' j hj; omega⟩
      · intro hj
        have h₁ : j ≤ r := by omega
        have h₂ : j < N := h₁.trans_lt hr.1
        exact mem_meshSlice.mpr ⟨h₂,
          hl.2.1.trans (hmono hl.1.le h₂.le hj.1),
          (hmono h₂.le hr.1.le h₁).trans_lt hr.2.2⟩
    let g := fun i : ℕ => 2*Real.pi*f (l+i)
    have hg (i : ℕ) : g (i+1)-g i = 2*Real.pi*d (l+i) := by
      change 2*Real.pi*f (l+(i+1))-2*Real.pi*f (l+i)=_
      rw [← Nat.add_assoc]; dsimp [d]; ring
    have hgap (i : ℕ) (hi : i ≤ r-l) : 4*ρ ≤ ‖1-phasor (g (i+1)-g i)‖ := by
      have hm : l+i ∈ S := by rw [HE,Finset.mem_Ico]; omega
      exact hg i ▸ integer_cell_phasor_gap _ ρ z hρ.le
        (mem_meshSlice.mp hm).2.1 (mem_meshSlice.mp hm).2.2.le
    have hm (i : ℕ) (hi : i < r-l) : g (i+1)-g i ≤ g (i+2)-g (i+1) := by
      rw [hg i,hg (i+1)]
      exact mul_le_mul_of_nonneg_left (hmono (by change l+i≤N; omega)
        (by change l+(i+1)≤N; omega) (by omega)) (by positivity)
    have HB := finite_phasor_monotone_increments g (r-l) (4*ρ) (by positivity) hgap hm
    have Hspan : (g (r-l+1)-g (r-l))-(g 1-g 0) ≤ 2*Real.pi := by
      rw [hg (r-l),show g 1-g 0=2*Real.pi*d l by simpa using hg 0,
        Nat.add_sub_of_le hlr]
      have h : d r-d l ≤ 1 := by linarith [hr.2.2,hl.2.1]
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Real.pi by positivity)]
    change ‖∑ i ∈ S, phasor (2*Real.pi*f i)‖ ≤ _
    rw [HE,sum_Ico_eq_sum_range,show r+1-l=r-l+1 by omega]
    exact HB.trans (add_le_add_left (div_le_div_of_nonneg_right Hspan (sq_nonneg _)) _)
  · change ‖∑ i ∈ S, phasor (2*Real.pi*f i)‖ ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp H]
    positivity

/-- Finite first-difference estimate with a positive lower separation.
    The integer cells are split exactly, including their boundaries.
    For d in [0,H], take m = H+1. -/
theorem quantitative_phasor_bound (f : ℕ → ℝ) (N m : ℕ) (lam ρ : ℝ)
    (hlam : 0 < lam) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (hstep : ∀ i < N, lam ≤ (f (i+2)-f (i+1))-(f (i+1)-f i))
    (hrange : ∀ i < N, -ρ ≤ f (i+1)-f i ∧ f (i+1)-f i < -ρ+m) :
    ‖∑ i ∈ range N, phasor (2*Real.pi*f i)‖ ≤
      (m:ℝ)*((2*ρ+lam)/lam+2*(4*ρ)⁻¹+2*Real.pi/(4*ρ)^2) := by
  let d := fun i => f (i+1)-f i
  let F := fun i => phasor (2*Real.pi*f i)
  have hmono : MonotoneOn d (Set.Iic N) := by
    intro i hi j hj hij
    have H := separated_mesh_span d N lam hstep j hj i hij
    exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)) hlam.le).trans H)
  have E : meshSlice N d (-ρ) (-ρ+(m:ℝ)*1) = range N := by
    ext i
    rw [mem_meshSlice,Finset.mem_range,mul_one]
    exact and_iff_left_of_imp (hrange i)
  have H := mesh_slice_subdivision m N d (-ρ) 1 zero_lt_one F
  rw [E] at H
  rw [H]
  apply (norm_sum_le _ _).trans
  have HC (j : ℕ) :
      ‖∑ i ∈ meshSlice N d (-ρ+(j:ℝ)*1) (-ρ+(j+1:ℕ)*1), F i‖ ≤
        (2*ρ+lam)/lam+2*(4*ρ)⁻¹+2*Real.pi/(4*ρ)^2 := by
    have h₁ : -ρ+(j:ℝ)*1 = (j:ℝ)-ρ := by ring
    have h₂ : -ρ+((j+1:ℕ):ℝ)*1 = (j:ℝ)+1-ρ := by push_cast; ring
    rw [h₁,h₂,mesh_slice_add_adjacent _ _ _ ((j:ℝ)+ρ) _ (by linarith) (by linarith)]
    apply (norm_add_le _ _).trans
    have Hbad := separated_mesh_slice_card d N lam ((j:ℝ)-ρ) ((j:ℝ)+ρ) hlam
      (by linarith) hstep
    have HD : ‖∑ i ∈ meshSlice N d ((j:ℝ)-ρ) ((j:ℝ)+ρ), F i‖ ≤ (2*ρ+lam)/lam := by
      apply (norm_sum_le _ _).trans
      simp only [F,phasor_norm,sum_const,nsmul_eq_mul,mul_one]
      exact (le_div_iff₀ hlam).2 (Hbad.trans_eq (by ring))
    have HG := good_integer_cell_phasor_bound f N ρ (j:ℤ) hρ hmono
    push_cast at HG
    linarith only [HD,HG]
  have HS := sum_le_sum (s:=range m) (fun j _ => HC j)
  simpa only [sum_const,card_range,nsmul_eq_mul] using HS


theorem square_root_unit_slope (c x : ℝ) (hc : 0 < c) (hx : 0 ≤ x) :
    0 ≤ deriv (fun t => Real.sqrt (candidateRadicand 0 c t)) x ∧
    deriv (fun t => Real.sqrt (candidateRadicand 0 c t)) x ≤ 1 := by
  have H := candidate_radical_deriv 0 c x (by simp only [candidateRadicand,zero_mul,add_zero]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by assumption))
  rw [H.deriv]
  unfold candidateJet1 candidateRadicand
  simp only [add_zero,zero_mul]
  have hroot : 0 < Real.sqrt (x^2+c) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨by positivity,?_⟩
  apply (div_le_one (by positivity)).2
  have HE := Real.sqrt_le_sqrt (show x^2 ≤ x^2+c by linarith)
  rw [Real.sqrt_sq hx] at HE
  linarith

theorem square_root_scaled_exponential_bound (c₀ c₁ B : ℝ)
    (hc₀ : 0 < c₀) (hB : 0 ≤ B) :
    ∃ L > 0, ∀ (c R x ρ : ℝ) (H N : ℕ),
      c ∈ Set.Icc c₀ c₁ → 0 < R → 0 ≤ x →
      x+((N+1:ℕ):ℝ)/R ≤ B → 0 < H → 0 < ρ → ρ ≤ 1/2 →
      ‖∑ j ∈ range N, phasor (2*Real.pi*(H*R*Real.sqrt ((x+j/R)^2+c)))‖ ≤
        ((H:ℝ)+1)*((2*ρ+(H:ℝ)*L/R)/((H:ℝ)*L/R)+
          2*(4*ρ)⁻¹+2*Real.pi/(4*ρ)^2) := by
  obtain ⟨L,hL,U,hU,HB⟩ := one_shift_curvature_uniform c₀ c₁ B hc₀ hB
  refine ⟨L,hL,?_⟩
  intro c R x ρ H N hc hR hx hEnd hH hρ hρ'
  have hc' : 0 < c := hc₀.trans_le hc.1
  let G := fun t => Real.sqrt (candidateRadicand 0 c t)
  let a := fun j : ℕ => x+(j:ℝ)/R
  let F := fun j => (H:ℝ)*R*G (a j)
  let lam := (H:ℝ)*L/R
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hG (t : ℝ) : HasDerivAt G (candidateJet1 0 c t) t :=
    candidate_radical_deriv 0 c t (by simp only [candidateRadicand,zero_mul,add_zero]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by assumption))
  have hG' (t : ℝ) : HasDerivAt (deriv G) (candidateJet2 0 c t) t := by
    have HE : deriv G = candidateJet1 0 c := funext fun y => (hG y).deriv
    rw [HE]
    exact candidate_jet_deriv 0 c t (by simp only [candidateRadicand,zero_mul,add_zero]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by assumption))
  have ha (j : ℕ) : a (j+1) = a j+1/R := by dsimp [a]; push_cast; ring
  have hIn (j : ℕ) (hj : j ≤ N+1) : a j ∈ Set.Icc 0 B := by
    refine ⟨by dsimp [a]; positivity,?_⟩
    apply le_trans _ hEnd
    dsimp [a]
    gcongr
  have hSp (i : ℕ) (hi : i < N) : lam ≤ (F (i+2)-F (i+1))-(F (i+1)-F i) := by
    have he₁ := ha i
    have he₂ : a (i+2) = a i+2*(1/R) := by rw [show i+2=(i+1)+1 by omega,ha,ha]; ring
    obtain ⟨t,ht,ht'⟩ := second_difference_mvt G (a i) (1/R) (by positivity)
      (fun z hz => (hG z).differentiableAt) (fun z hz => (hG' z).differentiableAt)
    have hT : t ∈ Set.Icc 0 B := by
      refine ⟨(hIn i (by omega)).1.trans ht.1.le,?_⟩
      exact ht.2.le.trans (he₂ ▸ (hIn (i+2) (by omega)).2)
    rw [(hG' t).deriv,← he₁,← he₂] at ht'
    have HE := mul_le_mul_of_nonneg_left (HB c hc t hT).1 (show 0≤(1/R)^2 by positivity)
    have HF := mul_le_mul_of_nonneg_left HE (show 0 ≤ (H:ℝ)*R by positivity)
    rw [← ht'] at HF
    calc
      lam = (H:ℝ)*R*((1/R)^2*L) := by dsimp [lam]; field_simp [hR.ne']; ring
      _ ≤ _ := HF
      _ = _ := by dsimp [F]; ring
  have hRa (i : ℕ) (hi : i < N) : 0 ≤ F (i+1)-F i ∧ F (i+1)-F i ≤ H := by
    obtain ⟨t,ht,he⟩ := phase_mesh_increment_mvt G (a i) (1/R) (by positivity)
      (fun z hz => (hG z).differentiableAt)
    have hT : 0 ≤ t := (hIn i (by omega)).1.trans ht.1.le
    have Hs := square_root_unit_slope c t hc' hT
    have HG := (div_eq_iff (one_div_ne_zero (ne_of_gt hR))).mp he
    rw [← ha] at HG
    have HH : F (i+1)-F i = (H:ℝ)*deriv G t := by
      dsimp [F]
      rw [← mul_sub,HG]
      field_simp [hR.ne']
      ring
    rw [HH]
    exact ⟨mul_nonneg hH'.le Hs.1,by simpa using mul_le_mul_of_nonneg_left Hs.2 hH'.le⟩
  have HB' := quantitative_phasor_bound F N (H+1) lam ρ hlam hρ hρ' hSp
    (fun i hi => by
      obtain ⟨h0,h1⟩ := hRa i hi
      push_cast
      constructor <;> linarith)
  simpa only [F,G,candidateRadicand,a,zero_mul,add_zero,Nat.cast_succ] using HB'

end ErdosT3
