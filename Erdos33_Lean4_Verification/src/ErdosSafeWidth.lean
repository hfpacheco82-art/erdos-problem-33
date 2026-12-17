import ErdosWidth
import ErdosRemovalLimits

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

def capZero (w : ℕ) : ℕ := ((w+1)/2)^2+w

theorem prefix_zero_iff (w d : ℕ) : Prefix w 0 d ↔ d ≤ capZero w := by
  let j := (w+1)/2
  have E := prefix_exact w 0 j d (by dsimp [j]; omega) (by dsimp [j]; omega)
  simpa [j,capZero,pow_two] using E

def safeWidth (d : ℕ) : ℕ :=
  if capZero (exactWidth d) = d then exactWidth d+1 else exactWidth d

theorem safe_width_spec (d : ℕ) :
    Both (safeWidth d) d ∧ Prefix (safeWidth d) 0 (d+1) ∧
      ∀ v < safeWidth d, ¬(Both v d ∧ Prefix v 0 (d+1)) := by
  obtain ⟨hb,hm⟩ := exact_width_all d
  have hc : d ≤ capZero (exactWidth d) := (prefix_zero_iff _ _).mp hb.1
  by_cases h : capZero (exactWidth d) = d
  · simp only [safeWidth,if_pos h]
    refine ⟨both_mono _ _ _ (by omega) hb, (prefix_zero_iff _ _).mpr ?_, ?_⟩
    · have H : ((exactWidth d+1)/2)^2 ≤ ((exactWidth d+1+1)/2)^2 := by gcongr; omega
      unfold capZero at h ⊢
      omega
    · intro v hv H
      by_cases he : v = exactWidth d
      · have HH := (prefix_zero_iff _ _).mp H.2
        rw [he,h] at HH
        omega
      · exact hm v (by omega) H.1
  · simp only [safeWidth,if_neg h]
    exact ⟨hb,(prefix_zero_iff _ _).mpr (by omega),fun v hv H => hm v hv H.1⟩

theorem prefix_zero_positive (w d x : ℕ) (H : Prefix w 0 d) (hx : 0 < x) (hxd : x < d) :
    ∃ t i : ℕ, 0<t ∧ i<w ∧ x=t^2+i := by
  obtain ⟨t,i,hi,he⟩ := H x hxd
  cases t with
  | zero =>
    simp at he
    exact ⟨1,x-1,by omega,by omega,by norm_num; omega⟩
  | succ t =>
    exact ⟨t+1,i,by omega,hi,by simpa [pow_two] using he⟩

noncomputable def safeResidualWidth (s : ℝ) (k : ℕ) : ℕ :=
  safeWidth (SquareResidual.b s (k+2)-SquareResidual.b s k)

noncomputable def safeResidualBlock (s : ℝ) (k : ℕ) : Finset ℕ :=
  (range (safeResidualWidth s k)).image (fun i => SquareResidual.lo s k+4*i)

def safeResidual (s : ℝ) (a : ℕ) : Prop :=
  a=1 ∨ a=2 ∨ ∃ k, a ∈ safeResidualBlock s k

theorem safe_residual_width_le (s : ℝ) (hs : 4/3 ≤ s) (k : ℕ) :
    safeResidualWidth s k ≤ SquareResidual.w s k := by
  let T := SquareResidual.T s k
  let d := SquareResidual.b s (k+2)-SquareResidual.b s k
  have hT : 0<T := by
    have H := SquareResidual.wpos s hs k
    unfold SquareResidual.w at H
    dsimp [T]; omega
  have hd : d ≤ T^2 := SquareResidual.Tsq s k
  have hex : exactWidth d ≤ 2*T-1 := by
    apply Nat.le_of_not_gt
    intro h
    have H : Both (2*T-1) d := by
      have HW : 2*T-1=2*(T-1)+1 := by omega
      rw [HW,both_odd]
      have E : T-1+1=T := by omega
      rw [E]
      have F : (T-1)*T+2*(T-1)+1=T*T+T-1 := by
        obtain ⟨u,hu⟩ : ∃ u, T=u+1 := ⟨T-1,by omega⟩
        rw [hu,Nat.add_sub_cancel]
        have HR : (u+1)*(u+1)+(u+1) = u*(u+1)+2*u+1+1 := by ring
        omega
      rw [F]
      rw [pow_two] at hd
      omega
    exact (exact_width_all d).2 _ h H
  change safeWidth d ≤ 2*T
  unfold safeWidth
  split_ifs <;> omega

theorem safe_residual_subset (s : ℝ) (hs : 4/3 ≤ s) (a : ℕ) :
    safeResidual s a → SquareResidual.A s a := by
  rintro (ha|ha|⟨k,hk⟩)
  · exact Or.inl ha
  · exact Or.inr (Or.inl ha)
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact Or.inr (Or.inr ⟨k,Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (safe_residual_width_le s hs k)),rfl⟩⟩)

theorem safe_residual_eventually_positive (s : ℝ) (hs : 4/3 ≤ s) (h1 : SquareResidual.b s 1=1) :
    ∃ B : ℕ, ∀ n ≥ B, ∃ a v : ℕ, 0<a ∧ 0<v ∧ safeResidual s a ∧ n=a+v^2 := by
  refine ⟨4*(max (SquareResidual.b s 2) (SquareResidual.b s 3)),?_⟩
  intro n hn
  let z := n/4
  let p := n%4%2
  let c := n%4/2
  have hz2 : SquareResidual.b s 2≤z := by
    have H := le_max_left (SquareResidual.b s 2) (SquareResidual.b s 3)
    dsimp [z]
    omega
  have hz3 : SquareResidual.b s 3≤z := by
    have H := le_max_right (SquareResidual.b s 2) (SquareResidual.b s 3)
    dsimp [z]
    omega
  obtain ⟨k,hk,hlo,hhi⟩ := SquareResidual.scale_exists s hs h1 c z
    (by dsimp [c]; omega) ((SquareResidual.b_ge_one s (by linarith) 2).trans hz2)
  have hk₂ : 2≤k := by
    by_contra! h
    have E : k=0 ∨ k=1 := by omega
    rcases E with H|H <;> rw [H] at hhi <;> norm_num at hhi <;> omega
  have nsplit : n=4*z+2*c+p := by dsimp [z,c,p]; omega
  have build (j t i : ℕ) (hj : j%2=c) (hi : i<safeResidualWidth s j)
      (ht : 0<2*t+p) (he : z=SquareResidual.b s j+t*(t+p)+i) :
      ∃ a v : ℕ, 0<a ∧ 0<v ∧ safeResidual s a ∧ n=a+v^2 := by
    let a := SquareResidual.lo s j+4*i
    have ha : safeResidual s a := Or.inr (Or.inr ⟨j,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩⟩)
    refine ⟨a,2*t+p,SquareResidual.positive_member s hs (safe_residual_subset s hs a ha),ht,ha,?_⟩
    have ep : p=0 ∨ p=1 := by dsimp [p]; omega
    have Et : (2*t+p)^2=4*(t*(t+p))+p := by
      rcases ep with h|h <;> rw [h] <;> ring
    rw [Et,nsplit,he]
    dsimp [a,SquareResidual.lo]
    rw [hj]
    omega
  have hp : p=0 ∨ p=1 := by dsimp [p]; omega
  rcases hp with hp|hp
  · by_cases H : SquareResidual.b s k<z
    · obtain ⟨t,i,ht,hi,hx⟩ := prefix_zero_positive _ _ _
        (safe_width_spec (SquareResidual.b s (k+2)-SquareResidual.b s k)).2.1
        (show 0<z-SquareResidual.b s k by omega)
        (show z-SquareResidual.b s k < (SquareResidual.b s (k+2)-SquareResidual.b s k)+1 by omega)
      exact build k t i hk hi (by omega) (by rw [hp]; simp only [add_zero, ← pow_two]; omega)
    · let j := k-2
      have hjk : j+2=k := by dsimp [j]; omega
      have HJ := SquareResidual.b_jump s hs j
      rw [hjk] at HJ
      obtain ⟨t,i,ht,hi,hx⟩ := prefix_zero_positive _ _ _
        (safe_width_spec (SquareResidual.b s (j+2)-SquareResidual.b s j)).2.1
        (show 0<z-SquareResidual.b s j by omega)
        (show z-SquareResidual.b s j < (SquareResidual.b s (j+2)-SquareResidual.b s j)+1 by rw [hjk]; omega)
      exact build j t i (by dsimp [j]; omega) hi (by omega) (by rw [hp]; simp only [add_zero, ← pow_two]; omega)
  · obtain ⟨t,i,hi,hx⟩ := (safe_width_spec (SquareResidual.b s (k+2)-SquareResidual.b s k)).1.2
      (z-SquareResidual.b s k) (by omega)
    exact build k t i hk hi (by omega) (by rw [hp]; omega)

theorem safe_residual_preserves_extrema (s : ℝ) (hs : 4/3 ≤ s) (h1 : SquareResidual.b s 1=1) :
    limsup (subsetRatio (safeResidual s)) atTop = SquareResidual.constant s ∧
    liminf (subsetRatio (safeResidual s)) atTop = liminf (SquareResidual.ratio s) atTop := by
  obtain ⟨B,hB⟩ := safe_residual_eventually_positive s hs h1
  have H := normalized_extrema_preserved s hs (safeResidual s) (safe_residual_subset s hs) B
    (fun n hn => by obtain ⟨a,v,_,_,ha,h⟩ := hB n hn; exact ⟨a,ha,v,h⟩)
  exact ⟨H.1.symm.trans (SquareResidual.limsup_nat s hs),H.2.symm⟩

end ErdosT3
