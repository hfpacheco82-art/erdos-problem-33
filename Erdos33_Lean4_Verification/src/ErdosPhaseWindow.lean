import ErdosResonance
import ErdosOscillation
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace ErdosT3

open Filter Finset Set
open scoped Topology BigOperators

theorem sqrt_window_detects (z w : ℕ) :
    (∃ u : ℕ, u^2 ≤ z ∧ z-u^2 < w) ↔ z-z.sqrt^2 < w := by
  constructor
  · rintro ⟨u,hu,hw⟩
    exact (Nat.sub_le_sub_left (pow_le_pow_left' (Nat.le_sqrt'.2 hu) 2) _).trans_lt hw
  · intro h
    exact ⟨z.sqrt, Nat.sqrt_le' _, h⟩

theorem sqrt_ramp_threshold (z w : ℕ) (hz : 0<z) :
    (∃ u : ℕ, u^2 ≤ z ∧ z-u^2 < w) ↔
      Real.sqrt z - (z.sqrt:ℝ) < (w:ℝ)/(Real.sqrt z + (z.sqrt:ℝ)) := by
  rw [sqrt_window_detects]
  have hsq : (Real.sqrt z)^2 = z := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : 0 < Real.sqrt z + (z.sqrt:ℝ) := by
    have H := Real.sqrt_pos.mpr (show (0:ℝ)<z by exact_mod_cast hz)
    positivity
  rw [lt_div_iff₀ hp]
  have HE : (Real.sqrt z - (z.sqrt:ℝ))*(Real.sqrt z+(z.sqrt:ℝ)) = (z:ℝ)-(z.sqrt:ℝ)^2 := by
    nlinarith only [hsq]
  rw [HE, ← Nat.cast_pow, ← Nat.cast_sub (Nat.sqrt_le' z)]
  exact_mod_cast (show z-z.sqrt^2 < w ↔ z-z.sqrt^2 < w from Iff.rfl)

theorem sqrt_integer_remainder_bounds (z : ℕ) :
    0 ≤ Real.sqrt z - (z.sqrt:ℝ) ∧ Real.sqrt z - (z.sqrt:ℝ) < 1 := by
  have sq := Real.sq_sqrt (Nat.cast_nonneg z)
  have hl : (z.sqrt:ℝ)^2 ≤ z := by exact_mod_cast Nat.sqrt_le' z
  have hu : (z:ℝ) < ((z.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' z
  have h₀ : (0:ℝ) ≤ z.sqrt := Nat.cast_nonneg _
  have h₁ := Real.sqrt_nonneg (z:ℝ)
  constructor
  · apply sub_nonneg.mpr
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show (0:ℝ) < z.sqrt+Real.sqrt z by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (show (0:ℝ) ≤ Real.sqrt z-((z.sqrt:ℝ)+1) by linarith)
      (show (0:ℝ) ≤ Real.sqrt z+((z.sqrt:ℝ)+1) by linarith)]

theorem phase_hasDerivAt (x : ℝ) :
    HasDerivAt phasor (phasor x * Complex.I) x := by
  have H := (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt
  have HH : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by simpa using H
  simpa [phasor] using (HH.mul_const Complex.I).cexp

theorem phase_lipschitz (x y : ℝ) : ‖phasor x - phasor y‖ ≤ |x-y| := by
  have H : LipschitzWith 1 phasor :=
    lipschitzWith_of_nnnorm_deriv_le (fun z => (phase_hasDerivAt z).differentiableAt)
      (fun z => by
        rw [(phase_hasDerivAt z).deriv,nnnorm_mul, ← NNReal.coe_le_coe]
        simp [phasor_norm])
  simpa [dist_eq_norm,Real.norm_eq_abs] using H.dist_le_mul x y

theorem phasor_eq_one_iff_integer (x : ℝ) :
    phasor (2*Real.pi*x)=1 ↔ ∃ z : ℤ, x = z := by
  unfold phasor
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z,hz⟩
    push_cast at hz
    have hI := mul_right_cancel₀ Complex.I_ne_zero (show
        2*(Real.pi:ℂ)*(x:ℂ)*Complex.I = 2*(Real.pi:ℂ)*(z:ℂ)*Complex.I by
          calc
            _ = (z:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := hz
            _ = _ := by ring)
    have hP : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    have E := mul_left_cancel₀ hP hI
    exact ⟨z,by exact_mod_cast E⟩
  · rintro ⟨z,rfl⟩
    refine ⟨z,?_⟩
    push_cast
    ring

private theorem finite_increment_extension (f : ℕ → ℝ) (N : ℕ) :
    ∃ g : ℕ → ℝ,
      (∀ i ≤ N+1, g i = f i) ∧
      (∀ i, g (i+1)-g i = f (min i N+1)-f (min i N)) := by
  let g := fun i : ℕ => if i ≤ N+1 then f i else f (N+1)+(i-(N+1):ℕ)*(f (N+1)-f N)
  refine ⟨g, fun i hi => if_pos hi, ?_⟩
  intro i
  by_cases H : i ≤ N
  · simp [g, H, show i+1≤N+1 by omega, show i≤N+1 by omega]
  · have hi : N < i := by omega
    rw [min_eq_right hi.le]
    by_cases HE : i=N+1
    · subst i
      simp [g, show ¬ N+1+1≤N+1 by omega]
    · have h₀ : ¬ i ≤ N+1 := by omega
      have h₁ : ¬ i+1 ≤ N+1 := by omega
      simp only [g, if_neg h₀, if_neg h₁]
      rw [show i+1-(N+1) = (i-(N+1))+1 by omega]
      push_cast
      ring

/-- Nonstationary phase on one finite run. A monotone sequence of phase
    increments has total variation exactly its endpoint span. -/
theorem finite_phasor_monotone_increments (f : ℕ → ℝ) (N : ℕ) (δ : ℝ) (hd : 0<δ)
    (hgap : ∀ i≤N, δ≤‖1-phasor (f (i+1)-f i)‖)
    (hmono : ∀ i<N, f (i+1)-f i ≤ f (i+2)-f (i+1)) :
    ‖∑ i ∈ range (N+1), phasor (f i)‖ ≤
      2*δ⁻¹ + ((f (N+1)-f N)-(f 1-f 0))/δ^2 := by
  obtain ⟨g,hg,hinc⟩ := finite_increment_extension f N
  have hG (i : ℕ) : δ≤‖1-phasor (g (i+1)-g i)‖ := by
    rw [hinc]
    exact hgap _ (min_le_right _ _)
  have HB := phasor_sum_bound g δ hd hG N
  have he : (∑ i ∈ range (N+1), phasor (f i)) =
      ∑ i ∈ range (N+1), phasor (g i) := by
    apply sum_congr rfl
    intro i hi
    rw [hg i (mem_range.mp hi).le]
  rw [he]
  refine HB.trans (add_le_add_left ?_ _)
  have hh (i : ℕ) (hi : i ∈ range N) :
      ‖phasor (g (i+2)-g (i+1))-phasor (g (i+1)-g i)‖ ≤
      (f (i+2)-f (i+1))-(f (i+1)-f i) := by
    rw [hinc (i+1), hinc i, min_eq_left (show i+1≤N by exact mem_range.mp hi),
      min_eq_left (show i≤N from (mem_range.mp hi).le)]
    exact (phase_lipschitz _ _).trans_eq (abs_of_nonneg (sub_nonneg.mpr (hmono i (mem_range.mp hi))))
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have H := sum_le_sum hh
  exact H.trans_eq (sum_range_sub (fun i => f (i+1)-f i) N)

theorem sqrt_ramp_threshold_uniform_error (z w : ℕ) (hz : 0<z) :
    0 ≤ (w:ℝ)/(Real.sqrt z + (z.sqrt:ℝ)) - w/(2*Real.sqrt z) ∧
    (w:ℝ)/(Real.sqrt z + (z.sqrt:ℝ)) - w/(2*Real.sqrt z) ≤ w/(2*z) := by
  let r := Real.sqrt z
  let u := (z.sqrt:ℝ)
  have hr : 0<r := Real.sqrt_pos.mpr (by exact_mod_cast hz)
  have hu : 0≤u := Nat.cast_nonneg _
  have hs : r^2=(z:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hh : 0 ≤ r-u ∧ r-u<1 := sqrt_integer_remainder_bounds z
  have hw : (0:ℝ)≤w := Nat.cast_nonneg _
  have H : (w:ℝ)/(r+u)-w/(2*r) = w*(r-u)/((2*r)*(r+u)) := by
    field_simp [show r ≠ 0 by positivity, show r+u ≠ 0 by positivity] <;> ring
  change 0 ≤ (w:ℝ)/(r+u)-w/(2*r) ∧ (w:ℝ)/(r+u)-w/(2*r) ≤ w/(2*z)
  rw [H]
  constructor
  · exact div_nonneg (mul_nonneg hw hh.1) (by positivity)
  · have hden : 2*(z:ℝ) ≤ (2*r)*(r+u) := by nlinarith [mul_nonneg hr.le hu]
    have hnum : (w:ℝ)*(r-u) ≤ w := by simpa using mul_le_mul_of_nonneg_left hh.2.le hw
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left hw (by positivity) hden)

theorem compact_phase_ratio_gap {f : ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hn : K.Nonempty) (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, ∀ z : ℤ, f x ≠ z) :
    ∃ δ > 0, ∀ x ∈ K, δ ≤ ‖1-phasor (2*Real.pi*(f x))‖ := by
  let g := fun x => ‖1-phasor (2*Real.pi*(f x))‖
  have hp : Continuous phasor := continuous_iff_continuousAt.mpr fun x =>
    (phase_hasDerivAt x).continuousAt
  have hg : ContinuousOn g K :=
    (continuousOn_const.sub (hp.comp_continuousOn (continuousOn_const.mul hf))).norm
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn hg
  refine ⟨g x, ?_, fun y hy => hmin hy⟩
  apply norm_pos_iff.mpr
  intro he
  have H : phasor (2*Real.pi*f x) = 1 := (sub_eq_zero.mp he).symm
  obtain ⟨z,hz⟩ := (phasor_eq_one_iff_integer (f x)).mp H
  exact h x hx z hz

theorem phase_mesh_increment_mvt (G : ℝ → ℝ) (x h : ℝ) (hh : 0<h)
    (hd : ∀ t ∈ Icc x (x+h), DifferentiableAt ℝ G t) :
    ∃ t ∈ Ioo x (x+h), (G (x+h)-G x)/h = deriv G t := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope G (show x<x+h by linarith)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
  exact ⟨t,ht,by simpa using he.symm⟩

theorem phase_mesh_increments_order (G : ℝ → ℝ) (x h : ℝ) (hh : 0<h)
    (hd : ∀ t ∈ Icc x ((x+h)+h), DifferentiableAt ℝ G t)
    (hm : MonotoneOn (deriv G) (Icc x ((x+h)+h))) :
    (G (x+h)-G x)/h ≤ (G ((x+h)+h)-G (x+h))/h := by
  obtain ⟨u,hu,Eu⟩ := phase_mesh_increment_mvt G x h hh fun t ht =>
    hd t ⟨ht.1,ht.2.trans (by linarith)⟩
  obtain ⟨v,hv,Ev⟩ := phase_mesh_increment_mvt G (x+h) h hh fun t ht =>
    hd t ⟨(show x≤x+h by linarith).trans ht.1,ht.2⟩
  rw [Eu,Ev]
  exact hm ⟨hu.1.le,hu.2.le.trans (by linarith)⟩
    ⟨(show x≤x+h by linarith).trans hv.1.le,hv.2.le⟩ (hu.2.le.trans hv.1.le)

/-- The constant depends only on the derivative range and the
    distance of its phase ratios from one. -/
theorem one_interval_mesh_sum_quantitative (G : ℝ → ℝ) (a b L U δ : ℝ)
    (hδ : 0<δ)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ G t)
    (hm : MonotoneOn (deriv G) (Icc a b))
    (hgap : ∀ t ∈ Icc a b, δ ≤ ‖1-phasor (2*Real.pi*(deriv G t))‖)
    (hL : ∀ t ∈ Icc a b, L ≤ deriv G t) (hU : ∀ t ∈ Icc a b, deriv G t ≤ U)
    (x h : ℝ) (N : ℕ) (hh : 0<h) (hax : a≤x) (hxb : x+(N+1:ℕ)*h≤b) :
    ‖∑ i ∈ range (N+1), phasor (2*Real.pi*(G (x+i*h)/h))‖ ≤
      2*δ⁻¹ + 2*Real.pi*(U-L)/δ^2 := by
  let f := fun i : ℕ => 2*Real.pi*(G (x+i*h)/h)
  let r := fun i : ℕ => x+i*h
  have hr (i : ℕ) : r (i+1) = r i+h := by dsimp [r]; push_cast; ring
  have hK (i : ℕ) (hi : i≤N+1) : r i ∈ Icc a b := by
    refine ⟨hax.trans ?_,?_⟩
    · dsimp [r]; exact le_add_of_nonneg_right (by positivity)
    · apply le_trans _ hxb
      dsimp [r]
      gcongr
  have inc (i : ℕ) :
      f (i+1)-f i = 2*Real.pi*((G (r i+h)-G (r i))/h) := by
    change 2*Real.pi*(G (r (i+1))/h)-2*Real.pi*(G (r i)/h) = _
    rw [hr i]; ring
  have value (i : ℕ) (hi : i≤N) :
      ∃ t ∈ Icc a b, f (i+1)-f i = 2*Real.pi*(deriv G t) := by
    have hu := hK i (by omega)
    have hv := hK (i+1) (by omega)
    rw [hr i] at hv
    obtain ⟨t,ht,he⟩ := phase_mesh_increment_mvt G (r i) h hh
      (fun z hz => hd z ⟨hu.1.trans hz.1,hz.2.trans hv.2⟩)
    exact ⟨t,⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩,by rw [inc,he]⟩
  have H := finite_phasor_monotone_increments f N δ hδ
    (fun i hi => by obtain ⟨t,ht,he⟩ := value i hi; rw [he]; exact hgap t ht) ?_
  · apply H.trans
    obtain ⟨t,ht,he⟩ := value N le_rfl
    obtain ⟨s,hs,hs'⟩ := value 0 (Nat.zero_le _)
    rw [he,hs']
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have E₁ : deriv G t ≤ U := hU t ht
    have E₂ : L ≤ deriv G s := hL s hs
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr E₁),
      mul_nonneg Real.pi_pos.le (sub_nonneg.mpr E₂)]
  · intro i hi
    rw [inc i, inc (i+1), hr i]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hu := hK i (by omega)
    have hv := hK (i+2) (by omega)
    rw [show i+2=(i+1)+1 by omega,hr (i+1),hr i] at hv
    have HS : Icc (r i) ((r i+h)+h) ⊆ Icc a b :=
      fun z hz => ⟨hu.1.trans hz.1,hz.2.trans hv.2⟩
    exact phase_mesh_increments_order G (r i) h hh (fun z hz => hd z (HS hz)) (hm.mono HS)

/-- A uniformly small perturbation of the derivative keeps the ratio
    away from one on a fixed good interval. This yields one bound for all
    sufficiently close phases and all meshes lying in that interval. -/
theorem one_interval_mesh_sum_robust (F : ℝ → ℝ) (a b : ℝ) (hab : a≤b)
    (hc : ContinuousOn F (Icc a b))
    (hres : ∀ t ∈ Icc a b, ∀ z : ℤ, F t ≠ z) :
    ∃ ε > 0, ∃ B : ℝ, ∀ (G : ℝ → ℝ),
      (∀ t ∈ Icc a b, DifferentiableAt ℝ G t) →
      MonotoneOn (deriv G) (Icc a b) →
      (∀ t ∈ Icc a b, |deriv G t-F t| ≤ ε) →
      ∀ (x h : ℝ) (N : ℕ), 0<h → a≤x → x+(N+1:ℕ)*h≤b →
        ‖∑ i ∈ range (N+1), phasor (2*Real.pi*(G (x+i*h)/h))‖ ≤ B := by
  obtain ⟨δ,hδ,hgap⟩ := compact_phase_ratio_gap isCompact_Icc
    (nonempty_Icc.mpr hab) hc hres
  have K : IsCompact (F '' Icc a b) := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨L,hL⟩ := K.bddBelow
  obtain ⟨U,hU⟩ := K.bddAbove
  let ε := δ/(4*Real.pi)
  have he : 0<ε := by dsimp [ε]; positivity
  have hε : 2*Real.pi*ε = δ/2 := by dsimp [ε]; field_simp [Real.pi_ne_zero] <;> ring
  refine ⟨ε,he,2*(δ/2)⁻¹+2*Real.pi*((U+ε)-(L-ε))/(δ/2)^2,?_⟩
  intro G hd hm heps x h N hh hax hxb
  apply one_interval_mesh_sum_quantitative G a b (L-ε) (U+ε) (δ/2) (by linarith) hd hm
    _ _ _ x h N hh hax hxb
  · intro t ht
    have H := norm_sub_le (1-phasor (2*Real.pi*deriv G t))
      (phasor (2*Real.pi*F t)-phasor (2*Real.pi*deriv G t))
    have E : 1-phasor (2*Real.pi*deriv G t)-(phasor (2*Real.pi*F t)-phasor (2*Real.pi*deriv G t)) =
      1-phasor (2*Real.pi*F t) := by ring
    rw [E] at H
    have hh := phase_lipschitz (2*Real.pi*F t) (2*Real.pi*deriv G t)
    have hdiff : |2*Real.pi*F t-2*Real.pi*deriv G t| ≤ δ/2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0≤2*Real.pi), abs_sub_comm, ← hε]
      exact mul_le_mul_of_nonneg_left (heps t ht) (by positivity)
    linarith [hgap t ht,hh.trans hdiff]
  · intro t ht
    have hl := hL (mem_image_of_mem F ht)
    linarith [(abs_le.mp (heps t ht)).1]
  · intro t ht
    have hu := hU (mem_image_of_mem F ht)
    linarith [(abs_le.mp (heps t ht)).2]


theorem finite_phasor_sum_bound (f : ℕ → ℝ) (N : ℕ) (δ : ℝ) (hd : 0<δ)
    (hgap : ∀ i≤N, δ≤‖1-phasor (f (i+1)-f i)‖) :
    ‖∑ i ∈ range (N+1), phasor (f i)‖ ≤ 2*δ⁻¹ +
      ∑ i ∈ range N, ‖phasor (f (i+2)-f (i+1))-phasor (f (i+1)-f i)‖/δ^2 := by
  obtain ⟨g,hg,hinc⟩ := finite_increment_extension f N
  have H (i : ℕ) : δ≤‖1-phasor (g (i+1)-g i)‖ := by
    rw [hinc]; exact hgap _ (min_le_right _ _)
  have HB := phasor_sum_bound g δ hd H N
  have he₁ : (∑ i ∈ range (N+1), phasor (f i)) =
      ∑ i ∈ range (N+1), phasor (g i) := by
    apply sum_congr rfl
    intro i hi
    rw [hg i (mem_range.mp hi).le]
  have he₂ : (∑ i ∈ range N, ‖phasor (g (i+2)-g (i+1))-phasor (g (i+1)-g i)‖/δ^2) =
      ∑ i ∈ range N, ‖phasor (f (i+2)-f (i+1))-phasor (f (i+1)-f i)‖/δ^2 := by
    apply sum_congr rfl
    intro i hi
    have H₀ := mem_range.mp hi
    rw [hg i (by omega),hg (i+1) (by omega),hg (i+2) (by omega)]
  simpa only [← he₁,he₂] using HB

/-- Curvature need not have constant sign. With a uniformly Lipschitz
    derivative, successive secant slopes cost at most twice the mesh
    size times its Lipschitz constant. Only slope resonances matter. -/
theorem one_interval_mesh_sum_bounded_curvature (G : ℝ → ℝ) (a b M δ : ℝ)
    (hM : 0≤M) (hδ : 0<δ)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ G t)
    (hlip : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |deriv G t-deriv G s|≤M*|t-s|)
    (hgap : ∀ t ∈ Icc a b, δ ≤ ‖1-phasor (2*Real.pi*(deriv G t))‖)
    (x h : ℝ) (N : ℕ) (hh : 0<h) (hax : a≤x) (hxb : x+(N+1:ℕ)*h≤b) :
    ‖∑ i ∈ range (N+1), phasor (2*Real.pi*(G (x+i*h)/h))‖ ≤
      2*δ⁻¹ + 4*Real.pi*M*(b-a)/δ^2 := by
  let f := fun i : ℕ => 2*Real.pi*(G (x+i*h)/h)
  let r := fun i : ℕ => x+i*h
  have hr (i : ℕ) : r (i+1) = r i+h := by dsimp [r]; push_cast; ring
  have hK (i : ℕ) (hi : i≤N+1) : r i ∈ Icc a b := by
    refine ⟨hax.trans ?_,?_⟩
    · dsimp [r]; exact le_add_of_nonneg_right (by positivity)
    · apply le_trans _ hxb
      dsimp [r]
      gcongr
  have inc (i : ℕ) :
      f (i+1)-f i = 2*Real.pi*((G (r i+h)-G (r i))/h) := by
    change 2*Real.pi*(G (r (i+1))/h)-2*Real.pi*(G (r i)/h) = _
    rw [hr i]; ring
  have value (i : ℕ) (hi : i≤N) :
      ∃ t ∈ Ioo (r i) (r i+h), t ∈ Icc a b ∧ f (i+1)-f i = 2*Real.pi*(deriv G t) := by
    have hu := hK i (by omega)
    have hv := hK (i+1) (by omega)
    rw [hr i] at hv
    obtain ⟨t,ht,he⟩ := phase_mesh_increment_mvt G (r i) h hh
      (fun z hz => hd z ⟨hu.1.trans hz.1,hz.2.trans hv.2⟩)
    exact ⟨t,ht,⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩,by rw [inc,he]⟩
  have H := finite_phasor_sum_bound f N δ hδ
    (fun i hi => by obtain ⟨t,_,ht,he⟩ := value i hi; rw [he]; exact hgap t ht)
  apply H.trans
  apply add_le_add_left
  have term (i : ℕ) (hi : i ∈ range N) :
      ‖phasor (f (i+2)-f (i+1))-phasor (f (i+1)-f i)‖ ≤ 4*Real.pi*M*h := by
    have Hi := mem_range.mp hi
    obtain ⟨t,ht,htK,he⟩ := value i Hi.le
    obtain ⟨s,hs,hsK,hse⟩ := value (i+1) (by omega)
    rw [hr i] at hs
    have hst : |s-t|≤2*h := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
    rw [hse,he]
    apply (phase_lipschitz _ _).trans
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    have H := mul_le_mul_of_nonneg_left ((hlip s hsK t htK).trans
      (mul_le_mul_of_nonneg_left hst hM)) (show 0≤2*Real.pi by positivity)
    convert H using 1 <;> ring
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have Hsum := sum_le_sum term
  rw [sum_const,card_range,nsmul_eq_mul] at Hsum
  apply Hsum.trans
  have hspan : (N:ℝ)*h ≤ b-a := by
    push_cast at hxb
    nlinarith
  have E := mul_le_mul_of_nonneg_left hspan (show 0≤4*Real.pi*M by positivity)
  linarith only [E, show (N:ℝ)*(4*Real.pi*M*h)=4*Real.pi*M*((N:ℝ)*h) by ring]


theorem derivative_lipschitz_of_second_bound (G : ℝ → ℝ) (a b M : ℝ)
    (hM : 0≤M)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv G) t)
    (hdd : ∀ t ∈ Icc a b, |deriv (deriv G) t| ≤ M) :
    ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |deriv G t-deriv G s|≤M*|t-s| := by
  intro t ht s hs
  have H (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hev : u<v) :
      |deriv G v-deriv G u| ≤ M*|v-u| := by
    obtain ⟨y,hy,he⟩ := phase_mesh_increment_mvt (deriv G) u (v-u) (sub_pos.mpr hev)
      (fun z hz => hd z ⟨hu.1.trans hz.1,by linarith [hz.2,hv.2]⟩)
    have hys : y ∈ Icc a b := ⟨hu.1.trans hy.1.le,by linarith [hy.2,hv.2]⟩
    rw [show u+(v-u)=v by ring] at he
    have H₀ := hdd y hys
    rw [← he, abs_div, abs_of_nonneg (sub_nonneg.mpr hev.le)] at H₀
    rw [abs_of_nonneg (sub_nonneg.mpr hev.le)]
    exact (div_le_iff₀ (sub_pos.mpr hev)).mp H₀
  rcases lt_trichotomy s t with h|rfl|h
  · exact H s t hs ht h
  · simp
  · simpa only [abs_sub_comm] using H t s ht hs h

/-- All phases in this neighbourhood of the limiting derivative obey
    the same exponential sum bound, without requiring monotone curvature. -/
theorem one_interval_mesh_sum_robust_second_bound (F : ℝ → ℝ) (a b M : ℝ) (hab : a≤b)
    (hM : 0≤M) (hc : ContinuousOn F (Icc a b))
    (hres : ∀ t ∈ Icc a b, ∀ z : ℤ, F t ≠ z) :
    ∃ ε > 0, ∃ B : ℝ, ∀ (G : ℝ → ℝ),
      (∀ t ∈ Icc a b, DifferentiableAt ℝ G t) →
      (∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv G) t) →
      (∀ t ∈ Icc a b, |deriv (deriv G) t| ≤ M) →
      (∀ t ∈ Icc a b, |deriv G t-F t| ≤ ε) →
      ∀ (x h : ℝ) (N : ℕ), 0<h → a≤x → x+(N+1:ℕ)*h≤b →
        ‖∑ i ∈ range (N+1), phasor (2*Real.pi*(G (x+i*h)/h))‖ ≤ B := by
  obtain ⟨δ,hδ,hgap⟩ := compact_phase_ratio_gap isCompact_Icc
    (nonempty_Icc.mpr hab) hc hres
  let ε := δ/(4*Real.pi)
  have he : 0<ε := by dsimp [ε]; positivity
  have hε : 2*Real.pi*ε = δ/2 := by dsimp [ε]; field_simp [Real.pi_ne_zero] <;> ring
  refine ⟨ε,he,2*(δ/2)⁻¹+4*Real.pi*M*(b-a)/(δ/2)^2,?_⟩
  intro G hd hdf hdd heps x h N hh hax hxb
  apply one_interval_mesh_sum_bounded_curvature G a b M (δ/2) hM (by linarith) hd
    (derivative_lipschitz_of_second_bound G a b M hM hdf hdd) _ x h N hh hax hxb
  intro t ht
  have H := norm_sub_le (1-phasor (2*Real.pi*deriv G t))
    (phasor (2*Real.pi*F t)-phasor (2*Real.pi*deriv G t))
  have E : 1-phasor (2*Real.pi*deriv G t)-(phasor (2*Real.pi*F t)-phasor (2*Real.pi*deriv G t)) =
      1-phasor (2*Real.pi*F t) := by ring
  rw [E] at H
  have hh := phase_lipschitz (2*Real.pi*F t) (2*Real.pi*deriv G t)
  have hdiff : |2*Real.pi*F t-2*Real.pi*deriv G t| ≤ δ/2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0≤2*Real.pi), abs_sub_comm, ← hε]
    exact mul_le_mul_of_nonneg_left (heps t ht) (by positivity)
  linarith [hgap t ht,hh.trans hdiff]

end ErdosT3
