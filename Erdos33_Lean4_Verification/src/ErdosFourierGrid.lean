import ErdosPhysicalPhase

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

noncomputable def meshSlice (N : ℕ) (g : ℕ → ℝ) (a b : ℝ) : Finset ℕ :=
  (range N).filter (fun j => g j ∈ Set.Ico a b)

theorem mem_meshSlice {j N : ℕ} {g : ℕ → ℝ} {a b : ℝ} :
    j ∈ meshSlice N g a b ↔ j < N ∧ a ≤ g j ∧ g j < b := by
  classical
  simp [meshSlice, and_assoc]

private theorem mesh_slice_eq_Icc {N : ℕ} {g : ℕ → ℝ} {a b : ℝ}
    (hg : Monotone g) (H : (meshSlice N g a b).Nonempty) :
    meshSlice N g a b = Finset.Icc ((meshSlice N g a b).min' H) ((meshSlice N g a b).max' H) := by
  let S := meshSlice N g a b
  let l := S.min' H
  let r := S.max' H
  have hl := mem_meshSlice.mp (S.min'_mem H)
  have hr := mem_meshSlice.mp (S.max'_mem H)
  ext j
  rw [Finset.mem_Icc]
  constructor
  · intro hj
    exact ⟨S.min'_le j hj, S.le_max' j hj⟩
  · intro hj
    exact mem_meshSlice.mpr ⟨lt_of_le_of_lt hj.2 hr.1,
      hl.2.1.trans (hg hj.1), lt_of_le_of_lt (hg hj.2) hr.2.2⟩

theorem affine_mesh_card_bound (N : ℕ) (x h a b : ℝ) (hh : 0 < h) (hab : a ≤ b) :
    ((meshSlice N (fun j => x+j*h) a b).card:ℝ)*h ≤ (b-a)+h := by
  let g := fun j : ℕ => x+j*h
  let S := meshSlice N g a b
  have hmono : Monotone g := by intro i j hij; dsimp [g]; gcongr
  by_cases H : S.Nonempty
  · let l := S.min' H
    let r := S.max' H
    have hl := mem_meshSlice.mp (S.min'_mem H)
    have hr := mem_meshSlice.mp (S.max'_mem H)
    have Hlr : l ≤ r := S.min'_le _ (S.max'_mem H)
    have HS : S = Finset.Icc l r := mesh_slice_eq_Icc hmono H
    have HE : S.card = r+1-l := by rw [HS, Nat.card_Icc]
    change (S.card:ℝ)*h ≤ _
    rw [HE, Nat.cast_sub (by omega : l ≤ r+1), Nat.cast_add, Nat.cast_one]
    dsimp [g] at hl hr
    linarith only [hl.2.1, hr.2.2, show ((r:ℝ)+1-l)*h=(r:ℝ)*h-(l:ℝ)*h+h by ring]
  · have HE := Finset.not_nonempty_iff_eq_empty.mp H
    change (S.card:ℝ)*h ≤ _
    simp [HE]
    linarith

theorem mesh_slice_phasor_bound (N : ℕ) (x h a b : ℝ) (hh : 0 < h) (hab : a ≤ b)
    (F : ℕ → ℝ) :
    h * ‖∑ j ∈ meshSlice N (fun j => x+j*h) a b, phasor (F j)‖ ≤ (b-a)+h := by
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh.le)
  simp only [phasor_norm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [mul_comm h]
  exact affine_mesh_card_bound N x h a b hh hab

/-- Drop at most the final sample to leave an endpoint for the last
    increment. No continuity of the phase outside the chosen interval is needed. -/
theorem mesh_slice_extend_bound (N : ℕ) (x h a b B : ℝ) (hh : 0 < h) (hB : 0 ≤ B)
    (F : ℕ → ℝ)
    (H : ∀ l r : ℕ, l < r → a ≤ x+l*h → x+r*h ≤ b →
      ‖∑ j ∈ Finset.Ico l r, phasor (F j)‖ ≤ B) :
    ‖∑ j ∈ meshSlice N (fun j => x+j*h) a b, phasor (F j)‖ ≤ B+1 := by
  let g := fun j : ℕ => x+j*h
  let S := meshSlice N g a b
  have hmono : Monotone g := by intro i j hij; dsimp [g]; gcongr
  by_cases HS : S.Nonempty
  · let l := S.min' HS
    let r := S.max' HS
    have hl := mem_meshSlice.mp (S.min'_mem HS)
    have hr := mem_meshSlice.mp (S.max'_mem HS)
    have Hlr : l ≤ r := S.min'_le _ (S.max'_mem HS)
    have HS' : S = Finset.Icc l r := mesh_slice_eq_Icc hmono HS
    have HE : S = Finset.Ico l (r+1) := by
      rw [HS']
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      change (l ≤ j ∧ j ≤ r) ↔ _
      omega
    change ‖∑ j ∈ S, phasor (F j)‖ ≤ _
    rw [HE, Finset.sum_Ico_succ_top Hlr]
    apply (norm_add_le _ _).trans
    rw [phasor_norm]
    apply add_le_add_right
    rcases eq_or_lt_of_le Hlr with he|hlt
    · simp [he, hB]
    · exact H l r hlt hl.2.1 hr.2.2.le
  · have HE := Finset.not_nonempty_iff_eq_empty.mp HS
    change ‖∑ j ∈ S, phasor (F j)‖ ≤ _
    simp [HE]
    linarith


theorem mesh_slice_subdivision (m N : ℕ) (g : ℕ → ℝ) (a δ : ℝ) (hδ : 0 < δ)
    (F : ℕ → ℂ) :
    (∑ i ∈ meshSlice N g a (a+m*δ), F i) =
      ∑ j ∈ range m, ∑ i ∈ meshSlice N g (a+j*δ) (a+(j+1:ℕ)*δ), F i := by
  classical
  let T := fun j : ℕ => meshSlice N g (a+j*δ) (a+(j+1:ℕ)*δ)
  have he : meshSlice N g a (a+m*δ) = (range m).biUnion T := by
    ext i
    rw [mem_meshSlice, Finset.mem_biUnion]
    constructor
    · rintro ⟨hiN,ha,hb⟩
      let v := (g i-a)/δ
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha) hδ.le
      have hv' : v < m := (div_lt_iff₀ hδ).2 (by linarith)
      let j : ℕ := ⌊v⌋₊
      have H₁ : (j:ℝ) ≤ v := Nat.floor_le hv
      have H₂ : v < (j:ℝ)+1 := Nat.lt_floor_add_one v
      refine ⟨j,mem_range.mpr (by exact_mod_cast H₁.trans_lt hv'), mem_meshSlice.mpr ⟨hiN,?_,?_⟩⟩
      · have := (le_div_iff₀ hδ).mp H₁
        linarith
      · have := (div_lt_iff₀ hδ).mp H₂
        push_cast
        linarith
    · rintro ⟨j,hj,H⟩
      obtain ⟨hi,h₁,h₂⟩ := mem_meshSlice.mp H
      refine ⟨hi,le_trans ?_ h₁, h₂.trans_le ?_⟩
      · exact le_add_of_nonneg_right (by positivity)
      · gcongr
        exact mem_range.mp hj
  rw [he]
  apply Finset.sum_biUnion
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  obtain ⟨_,hki,hki'⟩ := mem_meshSlice.mp hk
  obtain ⟨_,hkj,hkj'⟩ := mem_meshSlice.mp hk'
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have H : a+((i+1:ℕ):ℝ)*δ ≤ a+(j:ℝ)*δ := by gcongr; exact hlt
    linarith
  · have H : a+((j+1:ℕ):ℝ)*δ ≤ a+(i:ℝ)*δ := by gcongr; exact hlt
    linarith

noncomputable def resonantBins (m : ℕ) (a δ : ℝ) (S : Finset ℝ) : Finset ℕ :=
  (range m).filter (fun j => ∃ r ∈ S, a+j*δ ≤ r ∧ r ≤ a+(j+1:ℕ)*δ)

theorem resonant_bins_card_bound (m : ℕ) (a δ : ℝ) (hδ : 0 < δ) (S : Finset ℝ) :
    ((resonantBins m a δ S).card:ℝ) ≤ 3*(S.card:ℝ) := by
  classical
  let T := fun r : ℝ => meshSlice m (fun j => a+j*δ) (r-δ) (r+δ)
  have hsub : resonantBins m a δ S ⊆ S.biUnion T := by
    intro j hj
    obtain ⟨hjm,r,hr,hjr,hrj⟩ := mem_filter.mp hj
    refine mem_biUnion.mpr ⟨r, hr, mem_meshSlice.mpr ⟨mem_range.mp hjm,?_,?_⟩⟩
    · push_cast at hrj
      linarith
    · linarith
  have H₀ : (resonantBins m a δ S).card ≤ ∑ r ∈ S, (T r).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have H₁ : ((resonantBins m a δ S).card:ℝ) ≤ (∑ r ∈ S, (T r).card : ℕ) := by exact_mod_cast H₀
  push_cast at H₁
  apply H₁.trans
  have H (r : ℝ) : ((T r).card:ℝ) ≤ 3 := by
    have H := affine_mesh_card_bound m a δ (r-δ) (r+δ) hδ (by linarith)
    apply (le_of_mul_le_mul_right ?_ hδ)
    linarith
  simpa [mul_comm] using (Finset.sum_le_sum (fun r (_ : r ∈ S) => H r))


theorem mesh_subdivision_bound (m N : ℕ) (g : ℕ → ℝ) (a δ h C : ℝ)
    (hδ : 0 < δ) (hh : 0 ≤ h) (bad : Finset ℕ) (hbad : bad ⊆ range m) (F : ℕ → ℂ)
    (H : ∀ j ∈ range m,
      h*‖∑ i ∈ meshSlice N g (a+j*δ) (a+(j+1:ℕ)*δ), F i‖ ≤
        h*C + (if j ∈ bad then δ else 0)) :
    h*‖∑ i ∈ meshSlice N g a (a+m*δ), F i‖ ≤ (m:ℝ)*(h*C)+δ*(bad.card:ℝ) := by
  rw [mesh_slice_subdivision m N g a δ hδ F]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum H).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_range, ← Finset.sum_filter]
  have HE : (range m).filter (fun j => j ∈ bad) = bad := by
    ext j
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => hbad h
  rw [HE, Finset.sum_const, nsmul_eq_mul, mul_comm (bad.card:ℝ)]

theorem physical_candidate_local_slice_bound {J : ℕ} (s : ℝ) (hs : 1 < s)
    (w : Fin J → ℝ) (p u : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hu : Tendsto (fun k => u k/(s^k)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hres : ∀ x ∈ Icc a b, ∀ z : ℤ,
      deriv (candidatePhase 0 (fun l : Fin J => pastOffset s l.val) w) x ≠ z) :
    ∃ B ≥ 0, ∀ᶠ k : ℕ in atTop, ∀ (t : ℝ) (N : ℕ),
      ‖∑ j ∈ meshSlice N (fun j => t/s^k+j*(1/s^k)) a b, phasor
        (2*Real.pi*physicalCandidatePhase s k (p k) (u k) w (t+j))‖ ≤ B := by
  obtain ⟨B,hB⟩ := physical_candidate_local_fourier_bound s hs w p u hp hu ha hab hres
  refine ⟨max 0 B+1,by positivity,?_⟩
  filter_upwards [hB] with k hk t N
  refine mesh_slice_extend_bound N (t/s^k) (1/s^k) a b (max 0 B)
    (one_div_pos.mpr (pow_pos (by linarith) k)) (le_max_left ..) _ ?_
  intro l r hlr hl hr
  have Hpos : 0 < s^k := pow_pos (by linarith) _
  have HE₀ : (t+(l:ℝ))/s^k = t/s^k+(l:ℝ)*(1/s^k) := by ring
  have HE₁ : ((r-l-1)+1) = r-l := by omega
  have HE₂ : (t+(l:ℝ)+(((r-l-1)+1:ℕ):ℝ))/s^k = t/s^k+(r:ℝ)*(1/s^k) := by
    rw [HE₁,Nat.cast_sub hlr.le]
    ring
  have HH := hk (t+(l:ℝ)) (r-l-1) (HE₀.symm ▸ hl) (HE₂.symm ▸ hr)
  apply le_trans _ (le_max_right 0 B)
  rw [Finset.sum_Ico_eq_sum_range,← HE₁]
  convert HH using 2
  apply Finset.sum_congr rfl
  intro j hj
  congr 2
  push_cast
  ring


/-- The order of quantifiers is uniform in the starting point and the
    length of the sampled mesh. Only finitely many bins meet a limiting
    integer resonance; no monotonicity of the perturbed curvature is needed. -/
theorem physical_candidate_fourier_cancellation {J : ℕ} (s : ℝ) (hs : 1 < s)
    (w : Fin J → ℝ) (hw : w ≠ 0) (p u : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hu : Tendsto (fun k => u k/(s^k)^2) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ (t : ℝ) (N : ℕ),
      (1/s^k)*‖∑ j ∈ meshSlice N (fun j => t/s^k+j*(1/s^k)) a b, phasor
        (2*Real.pi*physicalCandidatePhase s k (p k) (u k) w (t+j))‖ ≤ ε := by
  classical
  intro ε hε
  let L := candidatePhase 0 (fun l : Fin J => pastOffset s l.val) w
  let S := (physical_candidate_finite_resonances s hs w hw (b:=b) ha).toFinset
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (6*(S.card:ℝ)*(b-a)/ε))
  have hm0 : 0 < (m:ℝ) := (le_max_left ..).trans_lt hm
  let δ := (b-a)/(m:ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) hm0
  have heq : a+m*δ = b := by
    dsimp [δ]
    field_simp [hm0.ne']
  let bad := resonantBins m a δ S
  have hbad : bad ⊆ range m := Finset.filter_subset _ _
  have hbadSmall : δ*(bad.card:ℝ) < ε/2 := by
    apply (mul_le_mul_of_nonneg_left (resonant_bins_card_bound m a δ hδ S) hδ.le).trans_lt
    have H := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hm)
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hm0).mpr
    nlinarith only [H]
  let F := fun (k : ℕ) (t : ℝ) (j : ℕ) => phasor
    (2*Real.pi*physicalCandidatePhase s k (p k) (u k) w (t+j))
  let h := fun k : ℕ => 1/s^k
  let g := fun k (t : ℝ) (j : ℕ) => t/s^k+j*(h k)
  have hpos (k : ℕ) : 0 < h k := one_div_pos.mpr (pow_pos (by linarith) _)
  have hbin (j : Fin m) : ∃ C ≥ 0, ∀ᶠ k : ℕ in atTop, ∀ t N,
      h k * ‖∑ i ∈ meshSlice N (g k t) (a+(j.val:ℝ)*δ) (a+(j.val+1:ℕ)*δ), F k t i‖ ≤
        h k * C + (if j.val ∈ bad then δ else 0) := by
    have hupper : a+(j.val+1:ℕ)*δ ≤ b := by
      rw [← heq]
      gcongr
      exact j.isLt
    have hlower : a ≤ a+(j.val:ℝ)*δ := le_add_of_nonneg_right (by positivity)
    have hspan : (a+(j.val+1:ℕ)*δ)-(a+(j.val:ℝ)*δ) = δ := by push_cast; ring
    have hab' : a+(j.val:ℝ)*δ ≤ a+(j.val+1:ℕ)*δ := by linarith
    by_cases hj : j.val ∈ bad
    · refine ⟨1,zero_le_one,Eventually.of_forall fun k t N => ?_⟩
      rw [if_pos hj, mul_one]
      have HH := mesh_slice_phasor_bound N (t/s^k) (h k) _ _ (hpos k) hab'
        (fun i => 2*Real.pi*physicalCandidatePhase s k (p k) (u k) w (t+i))
      rw [hspan] at HH
      simpa only [add_comm, g, F] using HH
    · have hres : ∀ x ∈ Icc (a+(j.val:ℝ)*δ) (a+(j.val+1:ℕ)*δ), ∀ z : ℤ,
          deriv L x ≠ z := by
        intro x hx z hz
        apply hj
        have hmem : x ∈ S := by
          apply (Set.Finite.mem_toFinset _).mpr
          exact ⟨⟨hlower.trans hx.1,hx.2.trans hupper⟩,z,hz⟩
        exact Finset.mem_filter.mpr ⟨mem_range.mpr j.isLt, x, hmem, hx.1, hx.2⟩
      obtain ⟨C,hC,HC⟩ := physical_candidate_local_slice_bound s hs w p u hp hu
        (ha.trans_le hlower) hab' hres
      refine ⟨C,hC,?_⟩
      filter_upwards [HC] with k hk t N
      rw [if_neg hj,add_zero]
      exact mul_le_mul_of_nonneg_left (hk t N) (hpos k).le
  choose C hC HC using hbin
  let M := ∑ j : Fin m, C j
  have HM : ∀ j, C j ≤ M := fun j => single_le_sum (fun j _ => hC j) (mem_univ j)
  have hMt : Tendsto (fun k => (m:ℝ)*(h k*M)) atTop (𝓝 0) := by
    have ht : Tendsto h atTop (𝓝 0) := by
      simpa [h,one_div] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hs)
    simpa only [zero_mul,mul_zero] using (ht.mul_const M).const_mul (m:ℝ)
  have hAll := Filter.eventually_all.mpr HC
  filter_upwards [hAll, Metric.tendsto_nhds.mp hMt (ε/2) (by positivity)] with k hgood hk t N
  have HH := mesh_subdivision_bound m N (g k t) a δ (h k) M hδ (hpos k).le bad hbad (F k t)
    (fun j hj => by
      let i : Fin m := ⟨j,mem_range.mp hj⟩
      exact (hgood i t N).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (HM i) (hpos k).le) _))
  rw [heq] at HH
  have he : (m:ℝ)*(h k*M) ≤ ε/2 := by
    rw [Real.dist_eq,sub_zero] at hk
    exact (le_abs_self _).trans hk.le
  exact HH.trans (by linarith)

end ErdosT3
