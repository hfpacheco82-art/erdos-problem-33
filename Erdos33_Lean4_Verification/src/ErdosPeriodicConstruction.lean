import ErdosPeriodicGrowth

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

theorem isolated_periodic_positive (m : ℕ) [NeZero m] (S Q : Finset (ZMod m))
    (L D H n : ℕ) (h : isolatedPeriodicCover m S Q L D H)
    (hn₀ : L+m^2≤ n) (hn₁ : n < L+D+m^2) (hn : (n:ZMod m)∈Q) :
    ∃ a t : ℕ, L≤ a ∧ a≤ L+H ∧ (a:ZMod m)∈S ∧ 0 < t ∧ n=a+t^2 := by
  obtain ⟨a,t,hL,hU,hS,he⟩ := h n hn₀ hn₁ hn
  by_cases ht : t=0
  · have Hn : n=a := by simpa [ht] using he
    have Hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hM : m^2≤ n := by omega
    let a' := n-m^2
    have hev : n=a'+m^2 := by dsimp [a']; omega
    have hE : (n:ZMod m)=(a':ZMod m)+(m:ZMod m)^2 := by
      simpa using congrArg (fun x : ℕ => (x:ZMod m)) hev
    rw [ZMod.natCast_self,zero_pow (by decide : (2:ℕ)≠0),add_zero] at hE
    refine ⟨a',m,by dsimp [a']; omega,by dsimp [a']; omega,?_,Hm,hev⟩
    rwa [← hE,Hn]
  · exact ⟨a,t,hL,hU,hS,Nat.pos_of_ne_zero ht,he⟩

noncomputable def periodicBlock (m : ℕ) (S : Finset (ZMod m)) (L H : ℕ) : Finset ℕ := by
  classical
  exact ((range (H+1)).image (fun j => L+j)).filter (fun a => (a:ZMod m)∈S)

theorem mem_periodicBlock (m : ℕ) (S : Finset (ZMod m)) (L H a : ℕ) :
    a∈periodicBlock m S L H ↔ L≤ a ∧ a≤ L+H ∧ (a:ZMod m)∈S := by
  classical
  simp only [periodicBlock,Finset.mem_filter,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,ha⟩
    exact ⟨by omega,by omega,ha⟩
  · rintro ⟨h0,h1,ha⟩
    exact ⟨⟨a-L,by omega,by omega⟩,ha⟩

theorem card_periodicBlock (m : ℕ) (S : Finset (ZMod m)) (L H : ℕ) :
    (periodicBlock m S L H).card=periodicCount m S L (H+1) := by
  classical
  unfold periodicCount
  rw [← sum_filter]
  have HE : periodicBlock m S L H =
      ((range (H+1)).filter (fun j => ((L+j:ℕ):ZMod m)∈S)).image (fun j => L+j) := by
    ext x
    rw [mem_periodicBlock]
    constructor
    · rintro ⟨h0,h1,ha⟩
      exact mem_image.mpr ⟨x-L,mem_filter.mpr ⟨mem_range.mpr (by omega),by
        rw [show L+(x-L)=x by omega]; exact ha⟩,by omega⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨h0,h1⟩ := mem_filter.mp hj
      exact ⟨by omega,by have := mem_range.mp h0; omega,h1⟩
  rw [HE,Finset.card_image_of_injective]
  · simp
  · intro j k h
    change L+j=L+k at h
    omega

theorem family_base_infty (q θ : ℝ) (hq : 1 < q) (hθ : 0<θ) :
    Tendsto (familyBase q θ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) (((b:ℝ)+1)/θ)] with k hk
  apply Nat.le_floor
  have H := (div_le_iff₀ hθ).mp hk
  have H' : (b:ℝ)+1≤ θ*q^k := by linarith only [H,show q^k*θ=θ*q^k by ring]
  nlinarith only [H',mul_nonneg (show 0≤ θ*q^k-1 by linarith) (show 0≤ θ*q^k by linarith),
    Nat.cast_nonneg (α:=ℝ) b]

theorem family_locate (q θ : ℝ) (hq : 1 < q) (hθ : 0<θ) (z : ℕ) (h0 : familyBase q θ 0 ≤ z) :
    ∃ k, familyBase q θ k≤ z ∧ z < familyBase q θ (k+1) := by
  have P : ∃ j, z < familyBase q θ j := by
    obtain ⟨j,hj⟩ := (tendsto_atTop.mp (family_base_infty q θ hq hθ) (z+1)).exists
    exact ⟨j,by omega⟩
  let j := Nat.find P
  have hj : z < familyBase q θ j := Nat.find_spec P
  have hj₀ : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he] at hj
    omega
  refine ⟨j-1,Nat.le_of_not_gt (Nat.find_min P (show j-1 < j by omega)),?_⟩
  rwa [show j-1+1=j by omega]

/-- Globally, the windows line up after translating their responsibility
    boundaries by m². An admissible block can always use a positive square. -/
theorem periodic_interleaving_eventual_coverage {ι : Type*} (I : Finset ι) (m : ℕ) [NeZero m]
    (S Q : ι → Finset (ZMod m)) (g : ι → ℕ) (q : ℝ) (hq : 1 < q) (θ : ι → ℝ)
    (hθ : ∀ i∈I, 0<θ i) (hg : ∀ i∈I, 0 < g i) (hgₘ : ∀ i∈I, g i≤ m)
    (hw : ∀ i∈I, everyRootWindow m (S i) (Q i) (g i))
    (hU : I.biUnion Q = Finset.univ) :
    ∃ B : ℕ, ∀ n≥ B, ∃ i, ∃ hi : i∈I, ∃ k a t : ℕ,
      let L := familyBase q (θ i) k
      let D := familyBase q (θ i) (k+1)-L
      let H := periodicMinWidth m (S i) (Q i) (g i) L D (hg i hi) (hgₘ i hi) (hw i hi)
      a∈periodicBlock m (S i) L H ∧ 0 < t ∧ n=a+t^2 := by
  classical
  let M := I.sup (fun i => familyBase q (θ i) 0)
  refine ⟨M+m^2,?_⟩
  intro n hn
  have Hq : (n:ZMod m)∈I.biUnion Q := by rw [hU]; simp
  obtain ⟨i,hi,hQi⟩ := Finset.mem_biUnion.mp Hq
  let z := n-m^2
  have hM : familyBase q (θ i) 0≤ M := Finset.le_sup (f:=fun i => familyBase q (θ i) 0) hi
  obtain ⟨k,hk₀,hk₁⟩ := family_locate q (θ i) hq (hθ i hi) z (by dsimp [z]; omega)
  let L := familyBase q (θ i) k
  let D := familyBase q (θ i) (k+1)-L
  let H := periodicMinWidth m (S i) (Q i) (g i) L D (hg i hi) (hgₘ i hi) (hw i hi)
  have hc : isolatedPeriodicCover m (S i) (Q i) L D H :=
    periodic_min_coverage m (S i) (Q i) (g i) L D (hg i hi) (hgₘ i hi) (hw i hi)
  obtain ⟨a,t,ha₀,ha₁,ha,ht,he⟩ := isolated_periodic_positive m (S i) (Q i) L D H n hc
    (by dsimp [L,z] at *; omega) (by dsimp [L,D,z] at *; omega) hQi
  exact ⟨i,hi,k,a,t,(mem_periodicBlock m (S i) L H a).mpr ⟨ha₀,ha₁,ha⟩,ht,he⟩

end ErdosT3
