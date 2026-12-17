import SquareEstimates
namespace SquareResidual
noncomputable section
open Finset Filter
open scoped BigOperators Topology

def countSet (s : ℝ) (N : ℕ) : Finset ℕ := by classical exact (range (N+1)).filter (A s)
def count (s : ℝ) (N : ℕ) : ℝ := ((countSet s N).card : ℝ)
def ratio (s : ℝ) (N : ℕ) : ℝ := count s N / Real.sqrt (N:ℝ)

lemma block_bounds (s : ℝ) (k n : ℕ) (h : n∈block s k) : lo s k≤n ∧ n≤hi s k := by
  obtain ⟨i,hiMem,e⟩:=mem_image.mp h
  have I := mem_range.mp hiMem
  unfold hi
  omega

lemma block_card (s : ℝ) (k : ℕ) : (block s k).card=w s k := by
  unfold block
  rw [card_image_of_injective]
  · simp
  · intro a b h
    change lo s k+4*a=lo s k+4*b at h
    omega

lemma lo_le_hi (s : ℝ) (k : ℕ) : lo s k≤hi s k := by unfold hi; omega

lemma lo_infty (s : ℝ) (hs : 4/3≤s) : Tendsto (lo s) atTop atTop := by
  have H := tendsto_pow_atTop_atTop_of_one_lt (show 1<s by linarith)
  apply tendsto_atTop.2
  intro n
  have E := tendsto_atTop.1 H ((n:ℝ)+10)
  filter_upwards [E] with k hk
  have hx : 0≤s^k := by positivity
  have h := (abs_le.mp (lo_error s k)).1
  have hl : (n:ℝ)≤lo s k := by
    nlinarith only [h,hk,mul_nonneg hx (show 0≤s^k-1 by linarith)]
  exact_mod_cast hl

lemma hi_infty (s : ℝ) (hs : 4/3≤s) : Tendsto (hi s) atTop atTop :=
  tendsto_atTop_mono (lo_le_hi s) (lo_infty s hs)

lemma order_tail (s : ℝ) (K : ℕ) (rule : ∀ i ≥ K, hi s i < lo s (i+1)) {i j : ℕ} (iGe : K ≤ i) (ijLt : i < j) : hi s i < lo s j := by
  have mono : Monotone (fun k : ℕ => lo s (K+k)) := by
    apply monotone_nat_of_le_succ
    intro k
    exact (lo_le_hi _ _).trans (rule _ (by omega)).le
  have H := rule i iGe
  have J : lo s (i+1)≤lo s j := by
    have H := mono (show i+1-K≤j-K by omega)
    simp only [show K+(i+1-K)=i+1 by omega,show K+(j-K)=j by omega] at H
    exact H
  exact H.trans_le J

lemma locate (s : ℝ) (hs : 4/3≤s) (K n : ℕ)
    (hK : ∀ i≥K,hi s i<lo s (i+1)) (hn : lo s K≤n) :
    ∃ k≥K, lo s k≤n ∧ n<lo s (k+1) := by
  have H := tendsto_atTop.1 (lo_infty s hs) (n+1)
  obtain ⟨u,hu⟩:=eventually_atTop.1 H
  have P : ∃ j,n<lo s (K+j) := ⟨u,by have := hu (K+u) (by omega); omega⟩
  let j := Nat.find P
  have hj : n<lo s (K+j) := Nat.find_spec P
  have h0 : 0<j := by
    by_contra! h
    have E : j=0 := by omega
    rw [E,add_zero] at hj
    omega
  refine ⟨K+(j-1),by omega,?_,?_⟩
  · by_contra! h
    have H := Nat.find_min' P h
    change j≤j-1 at H
    omega
  · have E : K+(j-1)+1=K+j := by omega
    rwa [E]

lemma count_upper (s : ℝ) (K k N : ℕ) (hk : K≤k)
    (hK : ∀ i≥K,hi s i<lo s (i+1)) (hN : N<lo s (k+1)) :
    count s N ≤ 2+sumw s k := by
  classical
  have H : countSet s N ⊆ ({1,2}:Finset ℕ) ∪ (range (k+1)).biUnion (block s) := by
    intro n hn
    obtain ⟨hn,ha⟩ := mem_filter.mp hn
    have hnn := mem_range.mp hn
    rcases ha with rfl|rfl|⟨j,hj⟩
    · simp
    · simp
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨j,mem_range.mpr ?_,hj⟩
      by_contra! H
      have Hj := (block_bounds _ _ _ hj).1
      by_cases hh : j=k+1
      · rw [hh] at Hj; omega
      · have HH := order_tail s K hK (show K≤k+1 by omega) (show k+1<j by omega)
        have h := lo_le_hi s (k+1)
        omega
  have C := card_le_card H
  have D := card_union_le ({1,2}:Finset ℕ) ((range (k+1)).biUnion (block s))
  have E := card_biUnion_le (s:=range (k+1)) (t:=block s)
  have E2 : ((range (k+1)).biUnion (block s)).card≤∑ j ∈ range (k+1), w s j := by
    simpa only [block_card] using E
  have B : (countSet s N).card≤2+∑ j ∈ range (k+1), w s j := by
    rw [show ({1,2}:Finset ℕ).card=2 by decide] at D
    omega
  unfold count sumw
  exact_mod_cast B

lemma count_lower (s : ℝ) (K k : ℕ) (hk : K≤k)
    (hK : ∀ i≥K,hi s i<lo s (i+1)) :
    sumw s k-(∑ j ∈ range K,(w s j:ℝ)) ≤ count s (hi s k) := by
  classical
  let I := Ico K (k+1)
  have hd : (I : Set ℕ).PairwiseDisjoint (block s) := by
    intro i hi j hj hij
    change i∈I at hi
    change j∈I at hj
    have hI := mem_Ico.mp hi
    have hJ := mem_Ico.mp hj
    apply disjoint_left.mpr
    intro n hni hnj
    have ni := block_bounds _ _ _ hni
    have nj := block_bounds _ _ _ hnj
    rcases lt_or_gt_of_ne hij with h|h
    · have h := order_tail s K hK hI.1 h
      omega
    · have h := order_tail s K hK hJ.1 h
      omega
  have H : I.biUnion (block s) ⊆ countSet s (hi s k) := by
    intro n hn
    obtain ⟨i,hi,hin⟩:=mem_biUnion.mp hn
    have hI := mem_Ico.mp hi
    have hiK : i≤k := by omega
    refine mem_filter.mpr ⟨mem_range.mpr ?_,Or.inr (Or.inr ⟨i,hin⟩)⟩
    have h := (block_bounds _ _ _ hin).2
    rcases hiK.eq_or_lt with rfl|hl
    · omega
    · have H := order_tail s K hK hI.1 hl
      have K := lo_le_hi s k
      omega
  have C := card_le_card H
  rw [card_biUnion hd] at C
  simp only [block_card] at C
  have S : (∑ i ∈ range K, (w s i:ℝ))+(∑ i ∈ Ico K (k+1), (w s i:ℝ))=sumw s k := by
    exact sum_range_add_sum_Ico _ (show K≤k+1 by omega)
  change (∑ i ∈ Ico K (k+1), w s i) ≤ _ at C
  have hc : (∑ i ∈ Ico K (k+1),(w s i:ℝ)) ≤ count s (hi s k) := by
    unfold count
    exact_mod_cast C
  linarith

#print axioms count_upper
#print axioms count_lower
end
end SquareResidual
