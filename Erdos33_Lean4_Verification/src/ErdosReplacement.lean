import ErdosDivisorGrowth
import ErdosLocalWindow

namespace ErdosT3

open Finset

theorem finite_substitute_divisor_capacity (a c : ℕ) (W : Finset ℕ) (hac : a≠c)
    (hW : ∀ n∈W, ∃ t : ℕ, n=a+t^2) :
    ((W.filter (fun n => n=c+(rootOf c n)^2)).card) ≤
      ((c:ℤ)-(a:ℤ)).natAbs.divisors.card := by
  classical
  let Y := W.filter (fun n => n=c+(rootOf c n)^2)
  change Y.card ≤ _
  let f : ℕ → ℤ×ℤ := fun n => ((rootOf a n : ℤ),(rootOf c n : ℤ))
  have make (n : ℕ) (hn : n ∈ Y) : n=a+(rootOf a n)^2 ∧ n=c+(rootOf c n)^2 := by
    obtain ⟨nm,hm⟩ := mem_filter.mp hn
    obtain ⟨t,ht⟩ := hW n nm
    exact ⟨by rwa [rootOf_eq ht],hm⟩
  have H (p : ℤ×ℤ) (hp : p ∈ Y.image f) : 0≤p.1 ∧ 0≤p.2 ∧ (a:ℤ)+p.1^2=(c:ℤ)+p.2^2 := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    have HN := make n hn
    change 0 ≤ (rootOf a n:ℤ) ∧ 0 ≤ (rootOf c n:ℤ) ∧
      (a:ℤ)+(rootOf a n:ℤ)^2=(c:ℤ)+(rootOf c n:ℤ)^2
    exact ⟨by positivity,by positivity,by exact_mod_cast HN.1.symm.trans HN.2⟩
  have B := divisor_capacity (a:ℤ) (c:ℤ) (by exact_mod_cast hac) (Y.image f) H
  rw [card_image_of_injOn] at B
  · exact B
  · intro n hn m hm he
    have HG : (rootOf a n:ℤ)=(rootOf a m:ℤ) := congrArg Prod.fst he
    have HF : rootOf a n=rootOf a m := by exact_mod_cast HG
    rw [(make n hn).1,(make m hm).1,HF]

theorem finite_replacement_height (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ (a M : ℕ) (W D : Finset ℕ), a≤M →
      (∀ n∈W, ∃ u : ℕ, n=a+u^2) →
      (∀ c∈D, c≤M ∧ c≠a) →
      (∀ n∈W, ∃ c∈D, ∃ u : ℕ, n=c+u^2) →
      (W.card:ℝ) ≤ D.card*C*(M:ℝ)^η := by
  obtain ⟨C,hC,hdiv⟩ := divisor_growth_all η hη
  refine ⟨C,hC,?_⟩
  intro a M W D ha hW hD hcov
  let hit := fun c n : ℕ => ∃ u : ℕ, n=c+u^2
  classical
  let B := C*(M:ℝ)^η
  have hB : 0≤B := by unfold B; positivity
  have hcap (c : ℕ) (hc : c ∈ D) : (W.filter (hit c)).card ≤ ⌊B⌋₊ := by
    have h := hD c hc
    have hdisp : ((c:ℤ)-(a:ℤ)).natAbs≤M := by omega
    have hne : ((c:ℤ)-(a:ℤ)).natAbs≠0 := by omega
    apply (Nat.le_floor_iff hB).mpr
    have E : W.filter (hit c) = W.filter (fun n => n=c+(rootOf c n)^2) := by
      ext n; simp only [mem_filter,hit]
      refine and_congr_right (fun _ => ⟨?_,?_⟩)
      · rintro ⟨t,ht⟩; rwa [rootOf_eq ht]
      · intro hh; exact ⟨_,hh⟩
    rw [E]
    calc
      _ ≤ ((((c:ℤ)-(a:ℤ)).natAbs.divisors.card : ℕ):ℝ) := by
        exact_mod_cast finite_substitute_divisor_capacity a c W h.2.symm hW
      _ ≤ C*(((c:ℤ)-(a:ℤ)).natAbs:ℝ)^η := hdiv _ hne
      _ ≤ B := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdisp) hη.le
  have h := finite_capacity W D hit ⌊B⌋₊ hcov hcap
  have h' : (W.card:ℝ) ≤ D.card*(⌊B⌋₊:ℝ) := by exact_mod_cast h
  exact h'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (Nat.floor_le hB) (by positivity))


/-- Quantitative lower bound for replacements, conditional only on the
    separately required existence of sufficiently many owner witnesses. -/
theorem replacement_power_lower (η K c₀ : ℝ) (hη : 0<η) (hK : 0<K) (hc₀ : 0<c₀) :
    ∃ c : ℝ, 0<c ∧ ∀ (b M a : ℕ) (W D : Finset ℕ), 0<b →
      (M:ℝ)≤K*b → a≤M →
      c₀*Real.sqrt (b:ℝ) ≤ W.card →
      (∀ n∈W, ∃ u : ℕ, n=a+u^2) →
      (∀ d∈D, d≤M ∧ d≠a) →
      (∀ n∈W, ∃ d∈D, ∃ u : ℕ, n=d+u^2) →
      c*(b:ℝ)^((1/2:ℝ)-η) ≤ D.card := by
  obtain ⟨C,hC,h⟩ := finite_replacement_height η hη
  refine ⟨c₀/(C*K^η),by positivity,?_⟩
  intro b M a W D hb hM ha hW hA hD hcov
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have H := hW.trans (h a M W D ha hA hD hcov)
  have HM : (M:ℝ)^η≤K^η*(b:ℝ)^η := by
    rw [← Real.mul_rpow hK.le hb'.le]
    exact Real.rpow_le_rpow (by positivity) hM hη.le
  have EE : c₀*Real.sqrt (b:ℝ) ≤ ((D.card:ℝ)*C)*(K^η*(b:ℝ)^η) :=
    H.trans (mul_le_mul_of_nonneg_left HM (by positivity))
  rw [Real.rpow_sub hb', ← Real.sqrt_eq_rpow]
  have hpos : 0 < (C*K^η)*((b:ℝ)^η) := by positivity
  rw [div_mul_div_comm]
  apply (div_le_iff₀ hpos).mpr
  linarith only [show ((D.card:ℝ)*C)*(K^η*(b:ℝ)^η) =
    (D.card:ℝ)*(C*K^η*(b:ℝ)^η) by ring,EE]

#print axioms replacement_power_lower
#print axioms finite_substitute_divisor_capacity
#print axioms finite_replacement_height
end ErdosT3
