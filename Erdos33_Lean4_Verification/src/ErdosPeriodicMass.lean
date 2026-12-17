import ErdosPeriodicCard

namespace ErdosT3

open Set Filter Finset
open scoped BigOperators Topology

noncomputable def periodicMinWidth (m : ℕ) (S Q : Finset (ZMod m)) (g L D : ℕ)
    (hg : 0 < g) (hgₘ : g≤ m) (hw : everyRootWindow m S Q g) : ℕ := by
  classical
  exact Nat.find (show ∃ H, isolatedPeriodicCover m S Q L D H from
    ⟨_,periodic_width_upper m S Q g L D hg hgₘ hw⟩)

theorem periodic_min_coverage (m : ℕ) (S Q : Finset (ZMod m)) (g L D : ℕ)
    (hg : 0 < g) (hgₘ : g≤ m) (hw : everyRootWindow m S Q g) :
    isolatedPeriodicCover m S Q L D (periodicMinWidth m S Q g L D hg hgₘ hw) := by
  classical
  unfold periodicMinWidth
  exact Nat.find_spec _

theorem periodic_width_and_mass_asymptotic (m : ℕ) [NeZero m] (S Q : Finset (ZMod m)) (g : ℕ)
    (hg : 0 < g) (hgₘ : g≤ m) (hw : everyRootWindow m S Q g)
    (hmin : ¬ everyRootWindow m S Q (g-1)) :
    ∃ B : ℕ, ∃ E : ℝ, ∀ L D : ℕ, B≤ D →
      let H := periodicMinWidth m S Q g L D hg hgₘ hw
      |(H:ℝ)-2*g*Real.sqrt D| ≤ E ∧
        |(periodicCount m S L (H+1):ℝ)-2*(S.card:ℝ)*g/m*Real.sqrt D| ≤ m+E+1 := by
  classical
  unfold everyRootWindow at hmin
  push_neg at hmin
  obtain ⟨q,hq,u,hu⟩ := hmin
  let B := (u+g+2*m+1)^2
  let E := (m:ℝ)+g^2+2*g*m+2*g
  refine ⟨B,E,?_⟩
  intro L D hD
  dsimp only
  let H := periodicMinWidth m S Q g L D hg hgₘ hw
  change |(H:ℝ)-2*g*Real.sqrt D| ≤ E ∧ _
  have hlo : 2*g*Nat.sqrt D ≤ H+m+g^2+2*g*m := periodic_width_lower m S Q g L D H u q hq hg
    (by intro a ha hb; exact hu a ha hb)
    (Nat.le_sqrt.mpr (by simpa [B,pow_two] using hD))
    (periodic_min_coverage m S Q g L D hg hgₘ hw)
  have hhi : H≤ 2*g*(Nat.sqrt (D+m^2)+1) := by
    unfold H periodicMinWidth
    exact Nat.find_min' _ (periodic_width_upper m S Q g L D hg hgₘ hw)
  have sqrt_nat_le (n : ℕ) : (Nat.sqrt n:ℝ) ≤ Real.sqrt n := by
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast (show (Nat.sqrt n)^2≤ n by simpa [pow_two] using Nat.sqrt_le n))
  have sqrt_nat_high (n : ℕ) : Real.sqrt n ≤ (Nat.sqrt n:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show n ≤ (Nat.sqrt n+1)^2 by simpa [pow_two] using (Nat.lt_succ_sqrt n).le)
  have hsplit : Real.sqrt (D+m^2:ℕ) ≤ Real.sqrt D+m := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    push_cast
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) D),
      mul_nonneg (Real.sqrt_nonneg (D:ℝ)) (Nat.cast_nonneg (α:=ℝ) m)]
  have HH : |(H:ℝ)-2*g*Real.sqrt D| ≤ E := by
    have H₀ : (2:ℝ)*g*Nat.sqrt D ≤ (H:ℝ)+m+g^2+2*g*m := by exact_mod_cast hlo
    have H₁ : (H:ℝ)≤ 2*g*((Nat.sqrt (D+m^2):ℕ)+1:ℝ) := by exact_mod_cast hhi
    have hG : 0 ≤ (2:ℝ)*g := by positivity
    have H₂ := mul_le_mul_of_nonneg_left (sqrt_nat_high D) hG
    have H₃ := mul_le_mul_of_nonneg_left ((sqrt_nat_le (D+m^2)).trans hsplit) hG
    dsimp [E]
    exact abs_le.mpr ⟨by linarith only [H₀,H₂],by nlinarith only [H₁,H₃,Nat.cast_nonneg (α:=ℝ) m,sq_nonneg (g:ℝ)]⟩
  refine ⟨HH,?_⟩
  change |(periodicCount m S L (H+1):ℝ)-2*(S.card:ℝ)*g/m*Real.sqrt D| ≤ _
  let f : ℝ := (S.card:ℝ)/m
  have hf : 0≤ f := by dsimp [f]; positivity
  have hf₁ : f≤ 1 := (div_le_one₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))).mpr
    (by exact_mod_cast ((card_le_univ S).trans_eq (ZMod.card m)))
  have Hg : |(H:ℝ)+1-2*g*Real.sqrt D| ≤ E+1 := by
    have H' := (abs_add ((H:ℝ)-2*g*Real.sqrt D) 1).trans (add_le_add_right HH |(1:ℝ)|)
    rw [abs_one] at H'
    convert H' using 1
    ring
  have HE : (periodicCount m S L (H+1):ℝ)-2*(S.card:ℝ)*g/m*Real.sqrt D =
      ((periodicCount m S L (H+1):ℝ)-f*((H:ℝ)+1))+
       f*((H:ℝ)+1-2*g*Real.sqrt D) := by dsimp [f]; ring
  have HC := periodic_count_density_error m S L (H+1)
  push_cast at HC
  rw [HE]
  refine (abs_add ..).trans ?_
  rw [abs_mul,abs_of_nonneg hf]
  have Hq := (mul_le_mul_of_nonneg_left Hg hf).trans
    (mul_le_mul_of_nonneg_right hf₁ ((abs_nonneg _).trans Hg))
  linarith only [HC,Hq]

end ErdosT3
