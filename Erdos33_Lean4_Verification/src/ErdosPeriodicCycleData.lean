import ErdosPeriodicConstruction
import ErdosAsymmetricScales

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

structure PeriodicFamily (m : ℕ) where
  S : Finset (ZMod m)
  Q : Finset (ZMod m)
  g : ℕ
  gap_pos : 0 < g
  gap_le : g ≤ m
  window : everyRootWindow m S Q g
  minimum : ¬everyRootWindow m S Q (g-1)
  nonempty : S.Nonempty

noncomputable def familyWidth {m : ℕ} (f : PeriodicFamily m) (q θ : ℝ) (k : ℕ) : ℕ :=
  let L := familyBase q θ k
  let D := familyBase q θ (k+1)-L
  periodicMinWidth m f.S f.Q f.g L D f.gap_pos f.gap_le f.window

noncomputable def familyEnd {m : ℕ} (f : PeriodicFamily m) (q θ : ℝ) (k : ℕ) : ℕ :=
  familyBase q θ k+familyWidth f q θ k

noncomputable def familyBlock {m : ℕ} (f : PeriodicFamily m) (q θ : ℝ) (k : ℕ) : Finset ℕ :=
  periodicBlock m f.S (familyBase q θ k) (familyWidth f q θ k)

theorem eventual_absBound_to_all (f : ℕ → ℝ) (E : ℝ)
    (H : ∀ᶠ k in atTop, |f k|≤ E) :
    ∃ B : ℝ, 0≤ B ∧ ∀ k, |f k|≤ B := by
  obtain ⟨K,HK⟩ := eventually_atTop.mp H
  let A := ∑ k ∈ range K, |f k|
  have hA : 0≤ A := sum_nonneg (fun _ _ => abs_nonneg _)
  have he : 0≤ E := (abs_nonneg _).trans (HK K le_rfl)
  refine ⟨A+E,by positivity,?_⟩
  intro k
  by_cases hk : K≤ k
  · linarith only [HK k hk,hA]
  · have H := Finset.single_le_sum (f:=fun k => |f k|) (s:=range K)
      (fun j _ => abs_nonneg (f j)) (Finset.mem_range.mpr (Nat.lt_of_not_ge hk))
    change |f k|≤ A at H
    linarith only [H,he]

theorem family_mass_all_error {m : ℕ} [NeZero m] (f : PeriodicFamily m)
    (q θ : ℝ) (hq : 1 < q) (hθ : 0<θ) :
    ∃ C : ℝ, 0≤ C ∧ ∀ k : ℕ,
      |((familyBlock f q θ k).card:ℝ)-
        (2*slotLoad m f.g f.S*Real.sqrt (q^2-1)*θ)*q^k|≤ C := by
  obtain ⟨E,H⟩ := physical_family_mass m f.g f.S f.Q f.gap_pos f.gap_le f.window f.minimum q θ hq hθ
  apply eventual_absBound_to_all _ E
  simpa only [familyBlock,card_periodicBlock,familyWidth] using H

theorem family_origin_root_scale (q θ : ℝ) (hq : 1 < q) (hθ : 0<θ) :
    Tendsto (fun k : ℕ => Real.sqrt (familyBase q θ k)/q^k) atTop (𝓝 θ) := by
  have H := root_geometric_limit q (θ/2) 1 0 hq (by positivity) (familyBase q θ)
  have HE : 2*(θ/2)=θ := by ring
  rw [HE] at H
  apply H
  intro k
  have H₀ : (familyBase q θ k:ℝ) ≤ (θ*q^k)^2 := Nat.floor_le (sq_nonneg _)
  have H₁ : (θ*q^k)^2 < (familyBase q θ k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [show (4:ℝ)*(θ/2*q^k)^2=(θ*q^k)^2 by ring,zero_mul,add_zero]
  exact abs_le.mpr ⟨by linarith only [H₁],by linarith only [H₀]⟩

theorem family_width_over_square_zero {m : ℕ} [NeZero m] (f : PeriodicFamily m)
    (q θ : ℝ) (hq : 1 < q) (hθ : 0<θ) :
    Tendsto (fun k : ℕ => (familyWidth f q θ k:ℝ)/(q^k)^2) atTop (𝓝 0) := by
  obtain ⟨B,E,H⟩ := periodic_width_and_mass_asymptotic m f.S f.Q f.g f.gap_pos f.gap_le f.window f.minimum
  let κ := Real.sqrt (q^2-1)
  have hq₀ : 0 < q := by linarith
  have HI : Tendsto (fun k : ℕ => 1/q^k) atTop (𝓝 0) := by
    simpa [div_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ 1/q) ((div_lt_iff₀ hq₀).2 (by simpa using hq)))
  have HU := ((HI.pow 2).const_mul (E+2*f.g)).add (HI.const_mul (2*f.g*κ*θ))
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at HU
  refine squeeze_zero' (Filter.Eventually.of_forall (fun k => by positivity)) ?_ HU
  filter_upwards [tendsto_atTop.mp (family_difference_infty q θ hq hθ) B] with k hk
  let L := familyBase q θ k
  let D := familyBase q θ (k+1)-L
  let w := familyWidth f q θ k
  have HE := (H L D hk).1
  change |(w:ℝ)-2*f.g*Real.sqrt D|≤ E at HE
  have H₂ := (abs_le.mp (family_base_difference_error q θ hq hθ k)).2
  have HS : Real.sqrt D≤ κ*(θ*q^k)+1 := by
    have H := family_base_difference_error q θ hq hθ k
    have Hκ : (κ*(θ*q^k))^2=(q^2-1)*(θ*q^k)^2 := by
      dsimp [κ]
      rw [mul_pow,Real.sq_sqrt (by nlinarith only [hq,sq_nonneg (q-1)])]
    have HP : |(D:ℝ)-(κ*(θ*q^k))^2|≤ 1 := by rwa [Hκ]
    have HH := (abs_le.mp (nonneg_sqrt_difference_unit _ _ (by positivity) (by unfold κ; positivity) HP)).2
    linarith only [HH]
  have HW : (w:ℝ) ≤ (E+2*f.g)+(2*f.g*κ*θ)*q^k := by
    have H := mul_le_mul_of_nonneg_left HS (show 0≤(2:ℝ)*f.g by positivity)
    nlinarith only [H,(abs_le.mp HE).2]
  have hR : 0 < q^k := pow_pos hq₀ _
  change (w:ℝ)/(q^k)^2 ≤ _
  apply (div_le_iff₀ (pow_pos hR _)).2
  exact HW.trans_eq (by field_simp [hR.ne'] <;> ring)

theorem family_end_root_scale {m : ℕ} [NeZero m] (f : PeriodicFamily m)
    (q θ : ℝ) (hq : 1 < q) (hθ : 0<θ) :
    Tendsto (fun k : ℕ => Real.sqrt (familyEnd f q θ k)/q^k) atTop (𝓝 θ) := by
  have H₀ := (family_origin_root_scale q θ hq hθ).pow 2
  have H₁ : Tendsto (fun k : ℕ => (familyBase q θ k:ℝ)/(q^k)^2) atTop (𝓝 (θ^2)) := by
    refine H₀.congr (fun k => ?_)
    rw [div_pow,Real.sq_sqrt (by positivity)]
  have HF : Tendsto (fun k : ℕ => (familyEnd f q θ k:ℝ)/(q^k)^2) atTop (𝓝 (θ^2)) := by
    have H := H₁.add (family_width_over_square_zero f q θ hq hθ)
    rw [add_zero] at H
    refine H.congr (fun k => ?_)
    unfold familyEnd
    rw [Nat.cast_add,add_div]
  have H := Real.continuous_sqrt.continuousAt.tendsto.comp HF
  rw [Real.sqrt_sq hθ.le] at H
  refine H.congr (fun k => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity : 0 ≤ q^k)]

end ErdosT3
