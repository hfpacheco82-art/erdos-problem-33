import ErdosPeriodicCapacity

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

noncomputable def familyBase (q θ : ℝ) (k : ℕ) : ℕ := ⌊(θ*q^k)^2⌋₊

theorem family_base_difference_error (q θ : ℝ) (hq : 1 < q) (hθ : 0<θ) (k : ℕ) :
    let D := familyBase q θ (k+1)-familyBase q θ k
    |(D:ℝ)-(q^2-1)*(θ*q^k)^2| ≤ 1 := by
  let x := θ*q^k
  have hx : 0 < x := mul_pos hθ (pow_pos (by linarith : 0 < q) _)
  have e : (θ*q^(k+1))^2=q^2*x^2 := by dsimp [x]; rw [pow_succ q k]; ring
  have hA : (familyBase q θ k:ℝ) ≤ x^2 := Nat.floor_le (sq_nonneg _)
  have hA' : x^2 < (familyBase q θ k:ℝ)+1 := Nat.lt_floor_add_one _
  have hB : (familyBase q θ (k+1):ℝ) ≤ (θ*q^(k+1))^2 := Nat.floor_le (sq_nonneg _)
  have hB' : (θ*q^(k+1))^2 < (familyBase q θ (k+1):ℝ)+1 := Nat.lt_floor_add_one _
  have HH : familyBase q θ k≤ familyBase q θ (k+1) := by
    unfold familyBase
    apply Nat.floor_mono
    rw [e]
    change x^2 ≤ q^2*x^2
    have H : 1≤ q^2 := by nlinarith only [hq,sq_nonneg (q-1)]
    nlinarith only [mul_nonneg (show 0≤ q^2-1 by linarith) (sq_nonneg x)]
  rw [e] at hB hB'
  dsimp only
  rw [Nat.cast_sub HH]
  change |(familyBase q θ (k+1):ℝ)-familyBase q θ k-(q^2-1)*x^2| ≤ _
  exact abs_le.mpr ⟨by nlinarith only [hA,hA',hB,hB'],by nlinarith only [hA,hA',hB,hB']⟩

theorem nonneg_sqrt_difference_unit (d y : ℝ) (hd : 0≤ d) (hy : 0≤ y)
    (H : |d-y^2|≤ 1) :
    |Real.sqrt d-y|≤ 1 := by
  let r := Real.sqrt d
  have hr : 0≤ r := Real.sqrt_nonneg _
  have hR : r^2=d := Real.sq_sqrt hd
  obtain ⟨hl,hu⟩ := abs_le.mp H
  change |r-y|≤ 1
  apply abs_le.mpr
  constructor
  · by_contra! h
    have M := mul_pos (show 0 < y-r-1 by linarith) (show 0 < y+r by linarith)
    nlinarith only [hl,hR,M,hr,h]
  · by_contra! h
    have M := mul_pos (show 0 < r-y-1 by linarith) (show 0 < y+r by linarith)
    nlinarith only [hu,hR,M,hy,h]

theorem family_difference_infty (q θ : ℝ) (hq : 1 < q) (hθ : 0<θ) :
    Tendsto (fun k : ℕ => familyBase q θ (k+1)-familyBase q θ k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let c := (q^2-1)*θ^2
  have hc : 0 < c := by
    exact mul_pos (by nlinarith only [hq,sq_nonneg (q-1)]) (sq_pos_of_pos hθ)
  filter_upwards [tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) (max 1 (((b:ℝ)+1)/c))] with k hk
  let D := familyBase q θ (k+1)-familyBase q θ k
  have H := (abs_le.mp (family_base_difference_error q θ hq hθ k)).1
  have H' : (b:ℝ)+1≤ q^k*c := (div_le_iff₀ hc).mp ((le_max_right ..).trans hk)
  have H₁ : 1≤ q^k := (le_max_left ..).trans hk
  have H₂ := mul_le_mul_of_nonneg_right H' (show 0≤ q^k by linarith)
  have H₃ : (b:ℝ)≤ D := by
    dsimp [c] at H₂
    nlinarith only [H,H₂,H₁,mul_le_mul_of_nonneg_left H₁ (show 0≤(b:ℝ)+1 by positivity)]
  exact_mod_cast H₃

/-- The coefficient of the weight of an actual isolated periodic block.
    No phase product or optimum is assumed in deriving it. -/
theorem physical_family_mass (m g : ℕ) [NeZero m] (S Q : Finset (ZMod m))
    (hg : 0 < g) (hgₘ : g≤ m) (hw : everyRootWindow m S Q g) (hmin : ¬everyRootWindow m S Q (g-1))
    (q θ : ℝ) (hq : 1 < q) (hθ : 0<θ) :
    ∃ E : ℝ, ∀ᶠ k : ℕ in atTop,
      let L := familyBase q θ k
      let D := familyBase q θ (k+1)-L
      let H := periodicMinWidth m S Q g L D hg hgₘ hw
      |(periodicCount m S L (H+1):ℝ)-
        (2*slotLoad m g S*Real.sqrt (q^2-1)*θ)*q^k|≤ E := by
  obtain ⟨B,E,H⟩ := periodic_width_and_mass_asymptotic m S Q g hg hgₘ hw hmin
  let a := 2*slotLoad m g S
  have ha : 0≤ a := by dsimp [a,slotLoad]; positivity
  refine ⟨m+E+1+a,?_⟩
  filter_upwards [tendsto_atTop.mp (family_difference_infty q θ hq hθ) B] with k hk
  let L := familyBase q θ k
  let D := familyBase q θ (k+1)-L
  let H₀ := periodicMinWidth m S Q g L D hg hgₘ hw
  let y := Real.sqrt (q^2-1)*(θ*q^k)
  have q₀ : 0 < q := by linarith
  have hy : 0≤ y := by dsimp [y]; positivity
  have hy₂ : y^2=(q^2-1)*(θ*q^k)^2 := by
    dsimp [y]
    rw [mul_pow,Real.sq_sqrt (by nlinarith only [hq,sq_nonneg (q-1)])]
  have HE := family_base_difference_error q θ hq hθ k
  have HS : |Real.sqrt D-y|≤ 1 :=
    nonneg_sqrt_difference_unit _ _ (by positivity) hy (by rwa [hy₂])
  have HP : |(periodicCount m S L (H₀+1):ℝ)-a*Real.sqrt D| ≤ m+E+1 := by
    have HH := (H L D hk).2
    rw [show a*Real.sqrt D = 2*(S.card:ℝ)*g/m*Real.sqrt D by dsimp [a,slotLoad]; ring]
    exact HH
  change |(periodicCount m S L (H₀+1):ℝ)-(a*Real.sqrt (q^2-1)*θ)*q^k|≤ _
  have EY : (a*Real.sqrt (q^2-1)*θ)*q^k = a*y := by dsimp [y]; ring
  rw [EY,show (periodicCount m S L (H₀+1):ℝ)-a*y =
    ((periodicCount m S L (H₀+1):ℝ)-a*Real.sqrt D)+a*(Real.sqrt D-y) by ring]
  apply (abs_add ..).trans
  rw [abs_mul,abs_of_nonneg ha]
  linarith only [HP,mul_le_mul_of_nonneg_left HS ha]

end ErdosT3
