import ErdosOriginalFamily
import ErdosCandidateUniformity

namespace ErdosT3

open Filter Set Finset MeasureTheory
open scoped BigOperators Topology Interval

theorem physical_substitute_normalize (z e c u : ℕ) (he : e ≤ 1) (hc : 2 ≤ c)
    (H : 4*z+2*e = c+u^2) :
    ∃ (p d v : ℕ), p ≤ 1 ∧ c+p=4*d+2*e ∧ u=2*v+p ∧ z=d+v^2+p*v := by
  let p := u%2
  let v := u/2
  have hp : p ≤ 1 := by dsimp [p]; omega
  have Hu : u=2*v+p := by dsimp [v,p]; omega
  have hu4 : u^2%4=p := by
    rcases square_mod_four_even u with h|h <;> dsimp [p] <;> omega
  let d := (c+p-2*e)/4
  have hd : c+p=4*d+2*e := by dsimp [d]; omega
  have Hp : p^2=p := by interval_cases p <;> decide
  have HX : u^2=4*(v^2+p*v)+p := by
    rw [Hu]
    nlinarith only [Hp]
  exact ⟨p,d,v,hp,hd,Hu,by omega⟩

theorem physical_substitute_coordinates_unique (c e p d p' d' : ℕ)
    (hp : p ≤ 1) (hp' : p' ≤ 1) (H : c+p=4*d+2*e) (H' : c+p'=4*d'+2*e) :
    p=p' ∧ d=d' := by omega

theorem substitute_origin_near (c e p d b : ℕ) (he : e ≤ 1) (hp : p ≤ 1)
    (H : c+p=4*d+2*e) (U : ℝ) (hU : 0 ≤ U) (hu : |(c:ℝ)-4*b| ≤ U) :
    |(d:ℝ)-b| ≤ U+2 := by
  have H' := congrArg (fun x : ℕ => (x:ℝ)) H
  push_cast at H'
  have he' : (e:ℝ) ≤ 1 := by exact_mod_cast he
  have hp' : (p:ℝ) ≤ 1 := by exact_mod_cast hp
  have he₀ : 0 ≤ (e:ℝ) := Nat.cast_nonneg _
  have hp₀ : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  rw [abs_le]
  constructor <;> linarith

noncomputable def originalExteriorHits (s : ℝ) (k c : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (originalExteriorGapSet s k a b).filter
    (fun t => ∃ u : ℕ, originalTarget s k t = c+u^2)

theorem substitute_root_window (R α β δ η z v p u : ℝ)
    (hR : 0 < R) (hα : 0 < α) (hβ : α < β) (hδ : 0 < δ) (hδα : δ < α)
    (hv : 0 ≤ v) (hp : 0 ≤ p ∧ p ≤ 1)
    (hz : α^2 ≤ z ∧ z < β^2)
    (hrel : z = v^2+(p/R)*v+u)
    (hη : 0 < η) (hη₁ : η < (β+δ)^2-β^2)
    (hη₂ : η*(β+δ)+η < α^2-(α-δ)^2)
    (hU : |u| ≤ η) (hsmall : 1/R ≤ η) :
    α-δ ≤ v ∧ v < β+δ := by
  have hpR : 0 ≤ p/R ∧ p/R ≤ η :=
    ⟨div_nonneg hp.1 hR.le,(div_le_div_of_nonneg_right hp.2 hR.le).trans hsmall⟩
  have H₀ := mul_nonneg hpR.1 hv
  obtain ⟨hulo,huhi⟩ := abs_le.mp hU
  have Hhi : v < β+δ := by
    by_contra! h
    have Hβ : 0 ≤ β+δ := by linarith
    have H := pow_le_pow_left₀ Hβ h 2
    linarith only [hrel,hz.2,hulo,H₀,H,hη₁]
  have Hlo : α-δ ≤ v := by
    by_contra! h
    have H := pow_le_pow_left₀ hv h.le 2
    have H' := mul_le_mul hpR.2 Hhi.le hv hη.le
    linarith only [hrel,hz.1,huhi,H,H',hη₂]
  exact ⟨Hlo,Hhi⟩

/-- At each horizon a single eligible physical substitute uses one
    parity and one shifted origin, for all of its hits. -/
theorem exterior_hits_le_prefix_candidates {J : ℕ}
    (s : ℝ) (hs : 1 < s) (k c : ℕ) (hc : 2 ≤ c)
    {α β δ η U : ℝ} (hα : 0 < α) (hβ : α < β) (hδ : 0 < δ) (hδα : δ < α)
    (hη : 0 < η) (hη₁ : η < (β+δ)^2-β^2)
    (hη₂ : η*(β+δ)+η < α^2-(α-δ)^2)
    (hU : 0 ≤ U) (hcu : |(c:ℝ)-4*SquareResidual.b s k| ≤ U)
    (hsmall₁ : (U+2)/(s^k)^2 ≤ η) (hsmall₂ : 1/s^k ≤ η) (hk : 2*J ≤ k) :
    (originalExteriorHits s k c (α^2) (β^2)).card = 0 ∨
    ∃ p d : ℕ, p ≤ 1 ∧ |(d:ℝ)-SquareResidual.b s k| ≤ U+2 ∧
      (originalExteriorHits s k c (α^2) (β^2)).card ≤
        prefixCandidateGapCount (J:=J) s k p d (α-δ) (β+δ) := by
  classical
  let S := originalExteriorHits s k c (α^2) (β^2)
  have he : k%2 ≤ 1 := by omega
  have hR : 0 < s^k := pow_pos (by linarith) _
  by_cases hS : S.Nonempty
  · right
    obtain ⟨t₀,ht₀⟩ := hS
    have HT (t : ℕ) (ht : t ∈ S) :
        t ∈ originalExteriorGapSet s k (α^2) (β^2) ∧ ∃ u : ℕ, originalTarget s k t = c+u^2 := by
      simpa only [S,originalExteriorHits,Finset.mem_filter] using ht
    obtain ⟨u₀,hu₀⟩ := (HT t₀ ht₀).2
    obtain ⟨p,d,v₀,hp,Hpd,_,_⟩ := physical_substitute_normalize _ _ c u₀ he hc hu₀
    have hdu := substitute_origin_near c _ p d (SquareResidual.b s k) he hp Hpd U hU hcu
    refine ⟨p,d,hp,hdu,?_⟩
    let T := (naturalSamples (s^k) (α-δ) (β+δ)).filter (fun v =>
      ∀ l : Fin J, ¬ ∃ j : ℕ, j^2 ≤ oldCandidateOrigin s k l.val p d v ∧
        oldCandidateOrigin s k l.val p d v-j^2 < SquareResidual.w s (k-2*(l.val+1)))
    let f := fun v : ℕ => d+v^2+p*v-SquareResidual.b s k
    change S.card ≤ T.card
    apply (Finset.card_le_card (t := T.image f) ?_).trans Finset.card_image_le
    intro t ht
    obtain ⟨HT',u,Hu⟩ := HT t ht
    obtain ⟨p',d',v,hp',Hpd',_,Ht⟩ := physical_substitute_normalize _ _ c u he hc Hu
    have Hids := physical_substitute_coordinates_unique c _ p d p' d' hp hp' Hpd Hpd'
    rcases Hids with ⟨rfl,rfl⟩
    have Hft : f v=t := by dsimp [f]; omega
    refine Finset.mem_image.mpr ⟨v,?_,Hft⟩
    have Hgap (l : Fin J) :
        ¬ ∃ j : ℕ, j^2 ≤ oldTargetOrigin s k l.val t ∧
          oldTargetOrigin s k l.val t-j^2 < SquareResidual.w s (k-2*(l.val+1)) := by
      have hPast : t ∈ allPastTargetGapSet s k (α^2) (β^2) := by
        have HH : t ∈ naturalSamples ((s^k)^2) (α^2) (β^2) ∧
            ∀ c, ExteriorOffset s k c → ¬ ∃ u : ℕ, originalTarget s k t = c+u^2 := by
          simpa only [originalExteriorGapSet,Finset.mem_filter] using HT'
        apply (original_past_gap_membership s hs k t _ _).mpr
        refine ⟨HH.1,?_⟩
        rintro i hi ⟨b,hb,u,hu⟩
        exact HH.2 b (Or.inr (Or.inr ⟨i,hi.ne,hb⟩)) ⟨u,hu⟩
      have H := (Finset.mem_filter.mp (show t ∈ (naturalSamples ((s^k)^2) _ _).filter _ from hPast)).2
      exact H l.val (by omega)
    have Hcast := congrArg (fun x : ℕ => (x:ℝ)) Ht
    push_cast at Hcast
    have Hrel : (t:ℝ)/(s^k)^2 = ((v:ℝ)/s^k)^2+((p:ℝ)/s^k)*((v:ℝ)/s^k)+
        ((d:ℝ)-SquareResidual.b s k)/(s^k)^2 := by
      rw [div_pow,div_mul_div_comm,← pow_two,← add_div,← add_div]
      congr 1
      linarith only [Hcast]
    have Hsamples : t ∈ naturalSamples ((s^k)^2) (α^2) (β^2) :=
      Finset.filter_subset _ _ HT'
    have HS := (natural_sample_membership (sq_pos_of_pos hR) t).mp Hsamples
    have HP : (0:ℝ) ≤ p ∧ (p:ℝ) ≤ 1 := ⟨by positivity,by exact_mod_cast hp⟩
    have HB : |((d:ℝ)-SquareResidual.b s k)/(s^k)^2| ≤ η := by
      rw [abs_div,abs_of_nonneg (show 0 ≤ (s^k)^2 from sq_nonneg _)]
      exact (div_le_div_of_nonneg_right hdu (sq_nonneg _)).trans hsmall₁
    have Hwin := substitute_root_window (s^k) α β δ η ((t:ℝ)/(s^k)^2) ((v:ℝ)/s^k) p _
      hR hα hβ hδ hδα (by positivity) HP HS Hrel hη hη₁ hη₂ HB hsmall₂
    apply Finset.mem_filter.mpr
    refine ⟨(natural_sample_membership hR v).mpr Hwin,?_⟩
    intro l
    have heq : oldCandidateOrigin s k l.val p d v = oldTargetOrigin s k l.val t := by
      unfold oldCandidateOrigin oldTargetOrigin
      omega
    rw [heq]
    exact Hgap l
  · left
    simp [S, Finset.not_nonempty_iff_eq_empty.mp hS]

end ErdosT3
