import ErdosMoments

namespace ErdosT3

open Finset

def rootOf (a n : ℕ) : ℕ := Nat.sqrt (n-a)

theorem rootOf_eq {a n t : ℕ} (h : n=a+t^2) : rootOf a n=t := by
  subst n
  simp [rootOf,Nat.sqrt_eq']

theorem local_square_hit_capacity (L H R U a : ℕ) (hR : 0<R)
    (ha : a ≤ U) (hL : U+R^2 ≤ L) :
    ((Ico L (L+H)).filter (fun n => ∃ t ≤ L+H, n=a+t^2)).card ≤ H/(2*R)+1 := by
  classical
  let Y := (Ico L (L+H)).filter (fun n => ∃ t ≤ L+H, n=a+t^2)
  change Y.card ≤ _
  rcases Y.eq_empty_or_nonempty with h|h
  · simp [h]
  let n₀ := Y.min' h
  have hn0 : n₀ ∈ Y := min'_mem Y h
  have hmin (n : ℕ) (hn : n ∈ Y) : n₀ ≤ n := min'_le Y n hn
  have Hrep (n : ℕ) (hn : n ∈ Y) : n=a+(rootOf a n)^2 := by
    obtain ⟨t,_,ht⟩ := (mem_filter.mp hn).2
    rwa [rootOf_eq ht]
  have hw (n : ℕ) (hn : n ∈ Y) : L≤n ∧ n<L+H := mem_Ico.mp (mem_filter.mp hn).1
  let t₀ := rootOf a n₀
  have hr0 : R ≤ t₀ := by
    have hh := (hw n₀ hn0).1
    rw [Hrep n₀ hn0] at hh
    by_contra! h
    have Hs := Nat.pow_lt_pow_left (n := 2) h (by decide)
    change rootOf a n₀ ^ 2 < R^2 at Hs
    omega
  rw [← card_range (H/(2*R)+1)]
  apply card_le_card_of_injOn (fun n => rootOf a n-t₀)
  · intro n hn
    have Hn := hw n hn
    have H0 := hw n₀ hn0
    have Hr := Hrep n hn
    have H0r := Hrep n₀ hn0
    let t := rootOf a n
    change n=a+t^2 at Hr
    change n₀=a+t₀^2 at H0r
    have htm : t₀≤t := by
      by_contra! h
      have hh := Nat.pow_lt_pow_left (n := 2) h (by decide)
      have := hmin n hn
      omega
    have E : t^2=t₀^2+(t-t₀)*(t+t₀) := by
      conv_lhs => rw [← Nat.sub_add_cancel htm]
      conv_rhs => rhs; rhs; lhs; rw [← Nat.sub_add_cancel htm]
      ring
    have lb : 2*R≤t+t₀ := by omega
    have hh : (t-t₀)*(2*R) ≤ H := by
      have H' := Nat.mul_le_mul_left (t-t₀) lb
      omega
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0<2*R)).mpr hh))
  · intro n hn n' hn' he
    have hn0' := hmin n hn
    have hn0'' := hmin n' hn'
    have Hr := Hrep n hn
    have Hs := Hrep n' hn'
    have H0 := Hrep n₀ hn0
    have bound (x : ℕ) (hX : n₀≤x) (hR : x=a+(rootOf a x)^2) : t₀≤rootOf a x := by
      by_contra! h
      have hh := Nat.pow_lt_pow_left (n := 2) h (by decide)
      change rootOf a x ^ 2 < rootOf a n₀ ^ 2 at hh
      omega
    have hn'0 := bound n hn0' Hr
    have hn''0 := bound n' hn0'' Hs
    change rootOf a n-t₀=rootOf a n'-t₀ at he
    have E' : rootOf a n=rootOf a n' := by omega
    rw [Hr,Hs,E']

theorem local_isolated_cover_window (A : Finset ℕ) (L H R U : ℕ)
    (hR : 0<R) (hU : ∀ a ∈ A, a ≤ U) (hL : U+R^2≤L)
    (hCov : ∀ n ∈ Ico L (L+H), ∃ a ∈ A, ∃ t : ℕ, n=a+t^2) :
    H ≤ A.card*(H/(2*R)+1) := by
  let hit := fun a n : ℕ => ∃ t ≤ L+H, n=a+t^2
  classical
  have Hc (n : ℕ) (hn : n ∈ Ico L (L+H)) : ∃ a ∈ A, hit a n := by
    obtain ⟨a,ha,t,ht⟩ := hCov n hn
    have hs : a+t^2 ≤ L+H := by rw [← ht]; exact (mem_Ico.mp hn).2.le
    exact ⟨a,ha,t,root_bound a t (L+H) hs,ht⟩
  have C := finite_capacity (Ico L (L+H)) A hit (H/(2*R)+1) Hc
    (fun a ha => local_square_hit_capacity L H R U a hR (hU a ha) hL)
  simpa using C


theorem local_isolated_cover_real (A : Finset ℕ) (L H R U : ℕ)
    (hR : 0<R) (hU : ∀ a ∈ A, a ≤ U) (hL : U+R^2≤L)
    (hCov : ∀ n ∈ Ico L (L+H), ∃ a ∈ A, ∃ t : ℕ, n=a+t^2) :
    (2*(R:ℝ)*H)/((H:ℝ)+2*R) ≤ A.card := by
  have H0 : (0:ℝ)<R := by exact_mod_cast hR
  have H1 : (0:ℝ)<2*(R:ℝ) := by positivity
  have hdiv : ((H/(2*R) : ℕ) : ℝ) ≤ (H:ℝ)/(2*(R:ℝ)) := by
    apply (le_div_iff₀ H1).mpr
    exact_mod_cast Nat.div_mul_le_self H (2*R)
  have hc : (H:ℝ) ≤ (A.card:ℝ)*(((H/(2*R):ℕ):ℝ)+1) := by
    exact_mod_cast local_isolated_cover_window A L H R U hR hU hL hCov
  have hc' : (H:ℝ) ≤ (A.card:ℝ)*((H:ℝ)/(2*(R:ℝ))+1) :=
    hc.trans (mul_le_mul_of_nonneg_left (add_le_add_right hdiv 1) (by positivity))
  have post := mul_le_mul_of_nonneg_right hc' H1.le
  have E : (A.card:ℝ)*((H:ℝ)/(2*(R:ℝ))+1)*(2*(R:ℝ)) =
      (A.card:ℝ)*((H:ℝ)+2*R) := by field_simp [ne_of_gt H0]
  rw [E] at post
  exact (div_le_iff₀ (by positivity : 0<(H:ℝ)+2*R)).mpr (by linarith only [post])

#print axioms local_isolated_cover_real
#print axioms local_square_hit_capacity
#print axioms local_isolated_cover_window
end ErdosT3
