import ErdosFourierWeakBox
import ErdosPhysicalTarget

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators ENNReal Topology

theorem weak_boxes_scaled {d j ι : Type*} [Fintype d] [Inhabited j] (l : Filter ι)
    (S : ι → Finset j) (e : ι → ℝ) (M : ℝ) (hM : 0 < M)
    (he : Tendsto (fun k => e k*((S k).card:ℝ)) l (𝓝 M))
    (X : ι → j → d → ℝ) (q : d → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hh : ∀ m : d → ℤ, m ≠ 0 →
      Tendsto (fun k => ((S k).card:ℝ)⁻¹ •
        ∑ t ∈ S k, phasor (2*Real.pi*(∑ i, (m i:ℝ)*X k t i))) l (𝓝 0)) :
    Tendsto (fun k => e k*(fractionalWeakCount (S k) (X k) q:ℝ)) l
      (𝓝 (M*∏ i, max 0 (1-q i))) := by
  classical
  let T := fun k => if (S k).Nonempty then S k else {default}
  have hT (k) : (T k).Nonempty := by
    dsimp [T]
    split <;> simp_all
  have H := (tendsto_order.mp he).1 0 hM
  have hS : ∀ᶠ k in l, (S k).Nonempty ∧ S k = T k := by
    filter_upwards [H] with k hk
    have H₀ : (S k).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hk
      simp at hk
    exact ⟨H₀,(if_pos H₀).symm⟩
  have hF (m : d → ℤ) (hm : m ≠ 0) :
      Tendsto (fun k => ((T k).card:ℝ)⁻¹ •
        ∑ t ∈ T k, phasor (2*Real.pi*(∑ i, (m i:ℝ)*X k t i))) l (𝓝 0) :=
    (hh m hm).congr' (hS.mono fun k hk => by rw [hk.2])
  have HP := empirical_phase_weak_box_tendsto l T hT X q hq hF
  have HT : (∏ i, ENNReal.ofReal (1-q i)) ≠ ⊤ := by
    apply ENNReal.prod_ne_top
    exact fun i _ => ENNReal.ofReal_ne_top
  have E := (ENNReal.tendsto_toReal HT).comp HP
  change Tendsto (fun k => (((T k).card:ℝ≥0∞)⁻¹ *
    (fractionalWeakCount (T k) (X k) q:ℝ≥0∞)).toReal) l _ at E
  have E' : Tendsto (fun k => ((T k).card:ℝ)⁻¹ * (fractionalWeakCount (T k) (X k) q:ℝ)) l
      (𝓝 (∏ i, max 0 (1-q i))) := by
    simpa only [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_prod, ENNReal.toReal_ofReal',max_comm] using E
  refine (he.mul E').congr' (hS.mono fun k hk => ?_)
  rw [← hk.2]
  have hcard : ((S k).card:ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hk.1).ne'
  rw [← mul_assoc, mul_assoc (e k),mul_inv_cancel₀ hcard,mul_one]

theorem physical_targets_weak_boxes_scaled {J : ℕ} (s : ℝ) (hs : 1 < s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (q : Fin J → ℝ) (hq : ∀ i, 0 ≤ q i) :
    Tendsto (fun k : ℕ => (1/(s^k)^2)*
      (fractionalWeakCount (naturalSamples ((s^k)^2) a b)
        (fun (t : ℕ) (i : Fin J) => Real.sqrt
          ((t:ℝ)+(SquareResidual.b s k:ℝ)-SquareResidual.b s (k-2*(i.val+1)))) q:ℝ))
      atTop (𝓝 ((b-a)*∏ i, max 0 (1-q i))) := by
  refine weak_boxes_scaled atTop _ _ _ (sub_pos.mpr hab) ?_ _ q hq ?_
  · convert physical_targets_mass s hs ha.le hab.le using 1
    ext k
    simp only [one_div,div_eq_mul_inv]
    ring
  · intro m hm
    have hw : (fun i : Fin J => (m i:ℝ)) ≠ 0 := by
      intro h; apply hm; ext i
      have H := congrFun h i
      simp only [Pi.zero_apply] at H ⊢
      exact_mod_cast H
    exact physical_target_normalized_fourier s hs _ hw ha hab

theorem physical_candidates_weak_boxes_scaled {J : ℕ} (s : ℝ) (hs : 1 < s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (p u : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (hu : Tendsto (fun k => u k/(s^k)^2) atTop (𝓝 0))
    (q : Fin J → ℝ) (hq : ∀ i, 0 ≤ q i) :
    Tendsto (fun k : ℕ => (1/s^k)*
      (fractionalWeakCount (naturalSamples (s^k) a b)
        (fun (t : ℕ) (i : Fin J) => Real.sqrt
          ((t:ℝ)^2+p k*t+(SquareResidual.b s k:ℝ)+u k-SquareResidual.b s (k-2*(i.val+1)))) q:ℝ))
      atTop (𝓝 ((b-a)*∏ i, max 0 (1-q i))) := by
  refine weak_boxes_scaled atTop _ _ _ (sub_pos.mpr hab) ?_ _ q hq ?_
  · convert physical_samples_mass s hs ha.le hab.le using 1
    ext k
    simp only [one_div,div_eq_mul_inv]
    ring
  · intro m hm
    have hw : (fun i : Fin J => (m i:ℝ)) ≠ 0 := by
      intro h; apply hm; ext i
      have H := congrFun h i
      simp only [Pi.zero_apply] at H ⊢
      exact_mod_cast H
    exact physical_candidate_normalized_fourier s hs _ hw p u hp hu ha hab

end ErdosT3
