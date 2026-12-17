import ErdosDivisors
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ErdosT3

open Filter Finset Set
open scoped Topology BigOperators

theorem single_prime_factor_bound (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 1≤C ∧ ∀ e : ℕ, (e:ℝ)+1 ≤ C*((2:ℝ)^η)^e := by
  let z := (2:ℝ)^η
  have hz : 1<z := Real.one_lt_rpow (by norm_num) hη
  have hz0 : 0<z := by linarith
  have hzi : z⁻¹ < 1 := (inv_lt_one₀ hz0).mpr hz
  have hz0i := (inv_pos.mpr hz0).le
  have ht := (tendsto_self_mul_const_pow_of_lt_one hz0i hzi).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hz0i hzi)
  have hc : Tendsto (fun e : ℕ => ((e:ℝ)+1)*(z⁻¹)^e) atTop (𝓝 0) := by
    simpa [add_mul] using ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)))
  let C := 1 + ∑ e ∈ range N, ((e:ℝ)+1)*(z⁻¹)^e
  have hC : 1 ≤ C := by
    dsimp [C]
    have H : 0 ≤ ∑ e ∈ range N, ((e:ℝ)+1)*(z⁻¹)^e := by positivity
    linarith
  refine ⟨C,hC,fun e => ?_⟩
  have hh : ((e:ℝ)+1)*(z⁻¹)^e ≤ C := by
    by_cases hn : N≤e
    · exact (hN e hn).le.trans hC
    · have hmem : e ∈ range N := mem_range.mpr (by omega)
      have := single_le_sum (f := fun i : ℕ => ((i:ℝ)+1)*(z⁻¹)^i) (fun i _ => by positivity) hmem
      dsimp [C]
      linarith
  rw [inv_pow, ← div_eq_mul_inv] at hh
  exact (div_le_iff₀ (pow_pos hz0 e)).mp hh

theorem exp_ge_succ (e : ℕ) : (e:ℝ)+1 ≤ (2:ℝ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [show (0:ℝ)≤e by positivity]

/-- Uniform divisor bound for every strictly positive exponent, directly
    from the prime factorization and a finite exceptional set of primes. -/
theorem divisor_growth_all (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, n≠0 → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^η := by
  obtain ⟨K,hK,hstep⟩ := single_prime_factor_bound η hη
  have hK0 : 0≤K := by linarith
  have H := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (H.eventually_ge_atTop (2:ℝ))
  refine ⟨K^M,by positivity,?_⟩
  intro n hn
  let P := n.primeFactors
  let F := fun p : ℕ => if p < M then K else 1
  let e := n.factorization
  have hf (p : ℕ) : 0 ≤ F p := by unfold F; split_ifs <;> positivity
  have bound (p : ℕ) (hp : p∈P) : (e p:ℝ)+1 ≤ F p*((p:ℝ)^η)^(e p) := by
    have H2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    unfold F
    split_ifs with h
    · refine (hstep (e p)).trans ?_
      gcongr
    · rw [one_mul]
      exact (exp_ge_succ (e p)).trans (pow_le_pow_left₀ (by norm_num) (hM p (by omega)) _)
  have hP : (∏ p ∈ P, F p) ≤ K^M := by
    have E : (∏ p ∈ P,F p) = (∏ _p ∈ P.filter (fun p => p<M), K) := by
      rw [prod_filter]
    rw [E,prod_const]
    apply pow_le_pow_right₀ hK
    calc
      _ ≤ (range M).card := Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = M := card_range _
  have FR : (∏ p ∈ P, ((p:ℝ)^η)^(e p)) = (n:ℝ)^η := by
    calc
      _ = ∏ p ∈ P, ((p:ℝ)^(e p))^η := by
        apply prod_congr rfl
        intro p _
        rw [← Real.rpow_mul_natCast (show (0:ℝ)≤p by positivity), mul_comm η,
          Real.rpow_natCast_mul (show (0:ℝ)≤p by positivity)]
      _ = (∏ p ∈ P, (p:ℝ)^(e p))^η := Real.finset_prod_rpow _ _ (by intros; positivity) _
      _ = (n:ℝ)^η := by
        have E : (∏ p ∈ P, p^(e p)) = n := by
          exact Nat.factorization_prod_pow_eq_self hn
        have EE : (∏ p ∈ P, (p:ℝ)^(e p)) = (n:ℝ) := by
          calc
            _ = (((∏ p ∈ P, p^(e p)) : ℕ):ℝ) := by push_cast <;> rfl
            _ = _ := by rw [E]
        rw [EE]
  calc
    (n.divisors.card:ℝ) = ∏ p ∈ P, ((e p:ℝ)+1) := by
      rw [Nat.card_divisors hn,Nat.cast_prod]
      exact prod_congr rfl fun _ _ => by push_cast; rfl
    _ ≤ ∏ p ∈ P, (F p*((p:ℝ)^η)^(e p)) := prod_le_prod (fun _ _ => by positivity) bound
    _ = (∏ p ∈ P, F p)*(n:ℝ)^η := by rw [prod_mul_distrib,FR]
    _ ≤ K^M*(n:ℝ)^η := mul_le_mul_of_nonneg_right hP (by positivity)

#print axioms divisor_growth_all
end ErdosT3
