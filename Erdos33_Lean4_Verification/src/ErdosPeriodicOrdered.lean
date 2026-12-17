import ErdosPeriodicCycleData
import ErdosOrderedCycleBridge

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

structure PeriodicCycle (m r : ℕ) (q : ℝ) where
  hr : 0 < r
  hq : 1 < q
  F : Fin r → PeriodicFamily m
  θ : Fin r → ℝ
  pos : ∀ i, 0 < θ i
  ordered : ∀ i j : Fin r, i.val+1=j.val → θ i<θ j
  seam : θ ⟨r-1,by omega⟩ < q*θ ⟨0,hr⟩

namespace PeriodicCycle

variable {m r : ℕ} {q : ℝ} (P : PeriodicCycle m r q)

def phase (n : ℕ) : Fin r := ⟨n%r,Nat.mod_lt _ P.hr⟩

theorem phase_div (k : ℕ) (i : Fin r) : P.phase (r*k+i.val)=i ∧ (r*k+i.val)/r=k := by
  constructor
  · apply Fin.ext
    unfold phase
    simp [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
  · simp [Nat.mul_add_div P.hr,Nat.div_eq_of_lt i.isLt]

noncomputable def lo (n : ℕ) : ℕ := familyBase q (P.θ (P.phase n)) (n/r)
noncomputable def hi (n : ℕ) : ℕ := familyEnd (P.F (P.phase n)) q (P.θ (P.phase n)) (n/r)
noncomputable def blk (n : ℕ) : Finset ℕ := familyBlock (P.F (P.phase n)) q (P.θ (P.phase n)) (n/r)

theorem lo_phase (k : ℕ) (i : Fin r) :
    P.lo (r*k+i.val)=familyBase q (P.θ i) k := by
  unfold lo
  rw [(P.phase_div k i).1,(P.phase_div k i).2]

theorem hi_phase (k : ℕ) (i : Fin r) :
    P.hi (r*k+i.val)=familyEnd (P.F i) q (P.θ i) k := by
  unfold hi
  rw [(P.phase_div k i).1,(P.phase_div k i).2]

theorem blk_phase (k : ℕ) (i : Fin r) :
    P.blk (r*k+i.val)=familyBlock (P.F i) q (P.θ i) k := by
  unfold blk
  rw [(P.phase_div k i).1,(P.phase_div k i).2]

theorem lo_le_hi (n : ℕ) : P.lo n≤ P.hi n := by unfold lo hi familyEnd; omega

theorem blk_bounds (n a : ℕ) (h : a∈P.blk n) : P.lo n≤ a ∧ a≤ P.hi n := by
  unfold blk familyBlock at h
  obtain ⟨H₁,H₂,_⟩ := (mem_periodicBlock ..).mp h
  exact ⟨H₁,H₂⟩

theorem lo_scale (i : Fin r) :
    Tendsto (fun k : ℕ => Real.sqrt (P.lo (r*k+i.val))/q^k) atTop (𝓝 (P.θ i)) := by
  simpa only [lo_phase] using family_origin_root_scale q (P.θ i) P.hq (P.pos i)

theorem hi_scale [NeZero m] (i : Fin r) :
    Tendsto (fun k : ℕ => Real.sqrt (P.hi (r*k+i.val))/q^k) atTop (𝓝 (P.θ i)) := by
  simpa only [hi_phase] using family_end_root_scale (P.F i) q (P.θ i) P.hq (P.pos i)

theorem hi_lo_phase_separated [NeZero m] (i : Fin r) :
    ∀ᶠ k : ℕ in atTop, P.hi (r*k+i.val)<P.lo (r*k+i.val+1) := by
  have hq₀ : 0 < q := by linarith [P.hq]
  have helper (c : ℝ) (hc : P.θ i < c)
      (H : Tendsto (fun k : ℕ => Real.sqrt (P.lo (r*k+i.val+1))/q^k) atTop (𝓝 c)) :
      ∀ᶠ k : ℕ in atTop, P.hi (r*k+i.val)<P.lo (r*k+i.val+1) := by
    obtain ⟨x,hx₁,hx₂⟩ := exists_between hc
    filter_upwards [(tendsto_order.mp (P.hi_scale i)).2 x hx₁,(tendsto_order.mp H).1 x hx₂] with k h₁ h₂
    have Hpos : 0 < q^k := pow_pos hq₀ _
    have HS := (div_lt_div_iff_of_pos_right Hpos).mp (h₁.trans h₂)
    exact_mod_cast ((Real.sqrt_lt_sqrt_iff (by positivity)).mp HS)
  by_cases h : i.val+1 < r
  · let j : Fin r := ⟨i.val+1,h⟩
    apply helper (P.θ j) (P.ordered i j rfl)
    exact (P.lo_scale j).congr (fun k => by dsimp [j]; rw [Nat.add_assoc])
  · let j : Fin r := ⟨0,P.hr⟩
    have hi : i.val+1=r := by have := i.isLt; omega
    have hlast : i=⟨r-1,by have := P.hr; omega⟩ := Fin.ext (by change i.val=r-1; omega)
    apply helper (q*P.θ j) (by rw [hlast]; exact P.seam)
    have H := ((P.lo_scale j).comp (tendsto_add_atTop_nat 1)).const_mul q
    refine H.congr (fun k => ?_)
    change q*(Real.sqrt (P.lo (r*(k+1)+j.val))/q^(k+1)) = _
    have E : r*k+i.val+1=r*(k+1)+j.val := by
      rw [Nat.mul_succ,Nat.add_assoc,hi]
      simp [j]
    rw [E,pow_succ q k]
    field_simp [hq₀.ne'] <;> ring

theorem separate [NeZero m] : ∀ᶠ n in atTop, P.hi n < P.lo (n+1) := by
  obtain ⟨K,HK⟩ := eventually_atTop.mp (Filter.eventually_all.mpr P.hi_lo_phase_separated)
  filter_upwards [eventually_ge_atTop (r*K)] with n hn
  let i := P.phase n
  let k := n/r
  have hk : K≤ k := (Nat.le_div_iff_mul_le P.hr).2 (by simpa [Nat.mul_comm] using hn)
  have he : r*k+i.val=n := Nat.div_add_mod n r
  exact he ▸ HK k hk i

theorem lo_infty [NeZero m] : Tendsto P.lo atTop atTop := by
  obtain ⟨K,HK⟩ := eventually_atTop.mp P.separate
  have HH (n : ℕ) : n≤ P.lo (K+n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have H := (P.lo_le_hi (K+n)).trans_lt (HK (K+n) (by omega))
      rw [Nat.add_assoc] at H
      omega
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (K+b)] with n hn
  have HE := HH (n-K)
  rw [show K+(n-K)=n by omega] at HE
  omega

noncomputable def asOrdered [NeZero m] (seed : Finset ℕ) : OrderedBlocks where
  B := P.blk
  lo := P.lo
  hi := P.hi
  seed := seed
  lo_le_hi := P.lo_le_hi
  bounds := P.blk_bounds
  lo_infty := P.lo_infty
  sep := P.separate

end PeriodicCycle
end ErdosT3
