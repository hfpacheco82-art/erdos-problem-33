import ErdosReplacementContract
import WBPositive
namespace ErdosT3.WB
open Finset Filter MeasureTheory SquareResidual
open scoped Topology Interval

/-- At most E.card exceptional indices t may be left uncovered in the window. -/
theorem count_except (s : ℝ) (k : ℕ) (D E : Finset ℕ) (a b : ℝ)
    (hc : ∀ t ∈ originalExteriorGapSet s k a b, t ∉ E →
      ∃ c ∈ D, ∃ u : ℕ, originalTarget s k t=c+u^2) :
    (originalExteriorGapSet s k a b).card ≤
      E.card + ∑ c ∈ D, (originalExteriorHits s k c a b).card := by
  classical
  refine (card_le_card ?_).trans ((card_union_le E
    (D.biUnion fun c => originalExteriorHits s k c a b)).trans
      (Nat.add_le_add_left card_biUnion_le _))
  intro t ht
  by_cases h : t ∈ E
  · exact mem_union_left _ h
  obtain ⟨c,hc',u,hu⟩ := hc t ht h
  exact mem_union_right _ (mem_biUnion.mpr ⟨c,hc',mem_filter.mpr ⟨ht,u,hu⟩⟩)

/-- One fixed window bounds the replacement cost, allowing a negligible
    fraction of missed targets. The exceptional set uses the window coordinate. -/
theorem window_rate (s : ℝ) (hs : 4/3 ≤ s)
    (D E : ℕ → Finset ℕ) (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k)
    (hUt : Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0))
    (hnear : ∀ᶠ k in atTop, ∀ c ∈ D k, |(c:ℝ)-4*b s k| ≤ U k)
    (hE : Tendsto (fun k => ((E k).card:ℝ)/(s^k)^2) atTop (𝓝 0))
    {α β : ℝ} (ha : 0<α) (hab : α<β) (hb : β^2<s^4-1)
    (hc : ∀ᶠ k in atTop, ∀ t ∈ originalExteriorGapSet s k (α^2) (β^2), t ∉ E k →
      ∃ c ∈ D k, ∃ u : ℕ, originalTarget s k t=c+u^2)
    (v : ℝ) (hv : 0<v) (hvα : v < 2*α) :
    ∀ᶠ k in atTop, v*s^k < ((D k).card:ℝ) := by
  let B := ∫ x in α..β, gapProfile ((s^2)⁻¹) x
  obtain ⟨hB,hAB⟩ := gap_window_integral_comparison s (by linarith) ha hab
  let M := (2*α+v)/(2*v)*B
  have H : 2*v*M=(2*α+v)*B := by unfold M; field_simp
  have J := mul_pos (sub_pos.mpr hvα) hB
  have hm : 0<M-B := by
    apply pos_of_mul_pos_right _ hv.le
    change 0 < v*(M-B)
    dsimp [B] at *
    nlinarith only [H,J]
  have hm0 : 0<M := by change 0<B at hB; linarith
  have hd := (original_exterior_gap_density s hs (sq_pos_of_pos ha)
    (pow_lt_pow_left₀ hab ha.le (by decide : (2:ℕ)≠0)) hb).sub hE
  rw [sub_zero] at hd
  have hlim := (tendsto_order.mp hd).1 (v*M) (by dsimp [B] at *; nlinarith only [H,J,hAB])
  have hcap := exterior_substitute_capacity s hs U hU hUt ha hab _ hm
  filter_upwards [hnear,hc,hlim,hcap] with k hn hk hlow hupper
  have hr : 0<s^k := pow_pos (by linarith) _
  have bound (c : ℕ) (h : c ∈ D k) :
      ((originalExteriorHits s k c (α^2) (β^2)).card:ℝ) ≤ M*s^k := by
    apply (div_le_iff₀ hr).mp
    have Hc := hupper c (hn c h)
    change _ ≤ B + (M-B) at Hc
    simpa using Hc
  have hh : ((originalExteriorGapSet s k (α^2) (β^2)).card:ℝ) ≤
      ((E k).card:ℝ)+∑ c ∈ D k, ((originalExteriorHits s k c (α^2) (β^2)).card:ℝ) := by
    exact_mod_cast count_except s k (D k) (E k) _ _ hk
  have ht := hh.trans (add_le_add_left (sum_le_sum bound) _)
  rw [sum_const,nsmul_eq_mul] at ht
  rw [← sub_div] at hlow
  have hl := (lt_div_iff₀ (sq_pos_of_pos hr)).mp hlow
  apply lt_of_mul_lt_mul_right _ (mul_pos hm0 hr).le
  nlinarith only [ht,hl]

/-- Sharp leading coefficient for a moving cutoff. Above N k, coverage
    is required, apart from an exceptional set of o(s^(2k)) targets. -/
theorem moving_cut_rigidity (s : ℝ) (hs : 4/3 ≤ s)
    (D : ℕ → Finset ℕ) (U : ℕ → ℝ) (hU : ∀ k, 0 ≤ U k)
    (hUt : Tendsto (fun k => U k/(s^k)^2) atTop (𝓝 0))
    (hnear : ∀ᶠ k in atTop, ∀ c ∈ D k, |(c:ℝ)-4*b s k| ≤ U k)
    (N : ℕ → ℕ) (L₀ : ℝ) (hl : L₀ < 4*s^4)
    (hN : ∀ᶠ k in atTop, (N k:ℝ) ≤ L₀*(s^k)^2)
    (E : ℕ → Finset ℕ)
    (hE : Tendsto (fun k => ((E k).card:ℝ)/(s^k)^2) atTop (𝓝 0))
    (hcov : ∀ᶠ k in atTop, ∀ n ≥ N k, n ∉ E k →
      ∃ c : ℕ, (ExteriorOffset s k c ∨ c ∈ D k) ∧ ∃ u : ℕ, n=c+u^2) :
    ∀ q < (1:ℝ), ∀ᶠ k in atTop, q < ((D k).card:ℝ)/w s k := by
  classical
  intro q hq
  let κ := coef s
  have hp : 0<κ := coef_pos s hs
  have hk : κ^2=s^4-1 := Real.sq_sqrt (Real.sqrt_pos.mp hp).le
  have hl' : Real.sqrt (max 0 (L₀/4-1)) < κ :=
    (Real.sqrt_lt (le_max_left ..) hp.le).2 (max_lt (sq_pos_of_pos hp) (by linarith))
  obtain ⟨α,hm,hακ⟩ := exists_between (max_lt hl' (show q*κ<κ by nlinarith))
  have h1 := (le_max_left ..).trans_lt hm
  have ha := (Real.sqrt_nonneg _).trans_lt h1
  have hqα := (le_max_right ..).trans_lt hm
  obtain ⟨β,hab,hβ⟩ := exists_between hακ
  have hb := (pow_lt_pow_left₀ hβ (ha.trans hab).le (by decide : (2:ℕ)≠0)).trans_eq hk
  have delta : 0<4*(1+α^2)-L₀ := by linarith [(Real.sqrt_lt (le_max_left ..) ha.le).mp h1, le_max_right (0:ℝ) (L₀/4-1)]
  have hh := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ (show 1<s by linarith)
    (by decide : (2:ℕ)≠0))
  have large : ∀ᶠ k : ℕ in atTop, 4/(4*(1+α^2)-L₀) ≤ (s^k)^2 := by
    simpa only [← pow_mul,Nat.mul_comm] using (tendsto_atTop.mp hh (4/(4*(1+α^2)-L₀)))
  let bad := fun k => (E k).image (fun n => n/4-b s k)
  have he : Tendsto (fun k => ((bad k).card:ℝ)/(s^k)^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hE
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_image_le
      (s:=E k) (f:=fun n => n/4-b s k))) (sq_nonneg _)
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt (show 0<2*α by positivity)
    (show q*(2*κ)<2*α by linarith))
  have hlarge := (tendsto_order.mp ((original_width_scale s hs).const_mul q)).2 v
    ((le_max_right ..).trans_lt hv)
  have hw : ∀ᶠ k in atTop, v*s^k < ((D k).card:ℝ) := by
    apply window_rate s hs D bad U hU hUt hnear he ha hab hb _ v
      ((le_max_left ..).trans_lt hv) hv'
    filter_upwards [large,hN,hcov] with k hbig hn hc t ht ht'
    obtain ⟨hmem,hout⟩ := Finset.mem_filter.mp
      (show t ∈ (naturalSamples ((s^k)^2) (α^2) (β^2)).filter _ from ht)
    have htlow := Nat.ceil_le.mp (Finset.mem_Ico.mp hmem).1
    have hcut : N k ≤ originalTarget s k t := by
      have hh' := (div_le_iff₀ delta).mp hbig
      have hvv : (N k:ℝ) ≤ 4*((t:ℝ)+b s k) := by
        nlinarith only [hn,hh',htlow,high_b s k]
      have hnat : N k ≤ 4*(t+b s k) := by exact_mod_cast hvv
      unfold originalTarget
      omega
    have hnot : originalTarget s k t ∉ E k := by
      intro h
      exact ht' (Finset.mem_image.mpr ⟨_,h,by unfold originalTarget; omega⟩)
    obtain ⟨c,hc',u,hu⟩ := hc _ hcut hnot
    rcases hc' with ho|hi
    · exact (hout c ho ⟨u,hu⟩).elim
    · exact ⟨c,hi,u,hu⟩
  filter_upwards [hw,hlarge] with k hw' hlim
  have hp' : 0<s^k := pow_pos (by linarith) _
  have hlt : q*(w s k:ℝ) / s^k < v := by simpa [mul_div_assoc] using hlim
  exact (lt_div_iff₀ (by exact_mod_cast wpos s hs k)).2
    (((div_lt_iff₀ hp').mp hlt).trans hw')

end ErdosT3.WB
