import ErdosFiniteFejer
import ErdosQuantitativeFourier

namespace ErdosT3

open Filter Set Finset
open scoped BigOperators Topology

theorem finite_arc_normalized_error (A N H : ℕ) (R σ p E B : ℝ)
    (hH : 0 < H) (hR : 0 < R) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hE : 0 ≤ E) (hB : (N:ℝ)/R ≤ B)
    (hτ : 1/(4*(H:ℝ)*σ^2) ≤ 1/2)
    (HB : (A:ℝ)*(1-1/(4*(H:ℝ)*σ^2)) ≤
      (p+2*σ+2/(H:ℝ))*((N:ℝ)+(H:ℝ)*E)) :
    (A:ℝ)/R ≤ p*((N:ℝ)/R)+
      2*((2*σ+2/(H:ℝ)+1/(4*(H:ℝ)*σ^2))*B + 5*((H:ℝ)*E/R)) := by
  let τ := 1/(4*(H:ℝ)*σ^2)
  let η := 2*σ+2/(H:ℝ)
  let n := (N:ℝ)/R
  let e := (H:ℝ)*E/R
  let T := (A:ℝ)/R
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hτ₀ : 0 ≤ τ := by dsimp [τ]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hη₁ : p+η ≤ 5 := by
    have H := (div_le_iff₀ (show 0<(H:ℝ) by positivity)).2
      (show (2:ℝ)≤2*H by linarith)
    dsimp [η]
    linarith
  have H := div_le_div_of_nonneg_right HB hR.le
  have H₀ : T*(1-τ) ≤ (p+η)*(n+e) := by
    have HE : T*(1-τ)=((A:ℝ)*(1-τ))/R := by dsimp [T]; ring
    rw [HE]
    refine H.trans_eq ?_
    dsimp [n,e,η,τ]
    ring
  have H₁ : (T-p*n)*(1-τ) ≤ (η+τ)*B+5*e := by
    have hpτ := mul_le_mul_of_nonneg_right hp' hτ₀
    have Hn := mul_le_mul (show η+p*τ≤η+τ by linarith) hB hn (by linarith)
    change (η+p*τ)*n ≤ (η+τ)*B at Hn
    have He := mul_le_mul_of_nonneg_right hη₁ he
    linarith only [H₀,Hn,He,
      show (p+η)*(n+e)-p*n*(1-τ)=(η+p*τ)*n+(p+η)*e by ring,
      show (T-p*n)*(1-τ)=T*(1-τ)-p*n*(1-τ) by ring]
  change T ≤ p*n+2*((η+τ)*B+5*e)
  by_cases hh : T-p*n ≤ 0
  · have Hpos : 0 ≤ (η+τ)*B+5*e := add_nonneg
      (mul_nonneg (add_nonneg hη hτ₀) (hn.trans hB)) (by linarith)
    linarith only [Hpos,hh]
  · have H := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-τ by linarith) (le_of_not_ge hh)
    linarith only [H,H₁]

theorem square_root_arc_count_explicit (c₀ c₁ B : ℝ) (hc₀ : 0 < c₀) (hB : 0 ≤ B) :
    ∃ K > 0, ∀ (c R x p σ : ℝ) (H N : ℕ),
      c ∈ Set.Icc c₀ c₁ → 0 < R → 0 ≤ x →
      x+((N+1:ℕ):ℝ)/R ≤ B → 2 ≤ H → 0 ≤ p → p ≤ 1 →
      0 < σ → σ ≤ 1 → 1/(4*(H:ℝ)*σ^2) ≤ 1/2 →
      ((range N).filter (fun j : ℕ => Int.fract (R*Real.sqrt ((x+(j:ℝ)/R)^2+c)) < p)).card/R ≤
        p*((N:ℝ)/R)+2*((2*σ+2/(H:ℝ)+1/(4*(H:ℝ)*σ^2))*B+
          5*(K/(H:ℝ)+K*(H:ℝ)^6/R)) := by
  obtain ⟨L,hL,HL⟩ := square_root_scaled_exponential_bound c₀ c₁ B hc₀ hB
  let K := 4/L+4+Real.pi
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro c R x p σ H N hc hR hx hEnd hH hp hp' hσ hσ' hτ
  have hH' : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1≤H by omega)
  let ρ := 1/(H:ℝ)^2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).2
    have H₂ : (2:ℝ) ≤ H := by exact_mod_cast hH
    nlinarith only [H₂,sq_nonneg ((H:ℝ)-2)]
  let E := (4/L)*(R/(H:ℝ)^2)+(4+Real.pi)*(H:ℝ)^5
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let f := fun j : ℕ => R*Real.sqrt ((x+j/R)^2+c)
  have HF (h : ℕ) (hh : 0 < h) (hhH : h < H) :
      ‖∑ j ∈ range N, cycleE (h*f j)‖ ≤ E := by
    have h₀ : 0 < (h:ℝ) := by exact_mod_cast hh
    have h₁ : (1:ℝ) ≤ h := by exact_mod_cast hh
    have h₂ : (h:ℝ) ≤ H := by exact_mod_cast hhH.le
    have HS := HL c R x ρ h N hc hR hx hEnd hh hρ hρ'
    have HH : 0 ≤ (2*ρ+(h:ℝ)*L/R)/((h:ℝ)*L/R)+
        2*(4*ρ)⁻¹+2*Real.pi/(4*ρ)^2 := by positivity
    have HE : ((2*ρ+(h:ℝ)*L/R)/((h:ℝ)*L/R)+2*(4*ρ)⁻¹+2*Real.pi/(4*ρ)^2) =
        2*R/((H:ℝ)^2*(h:ℝ)*L)+1+(H:ℝ)^2/2+Real.pi*(H:ℝ)^4/8 := by
      dsimp [ρ]
      field_simp [hR.ne',hH'.ne',h₀.ne',hL.ne']
      <;> ring
    have hp₂ : (H:ℝ)^2 ≤ (H:ℝ)^4 := pow_le_pow_right₀ hH₁ (by decide)
    have hp₄ : (1:ℝ) ≤ (H:ℝ)^4 := one_le_pow₀ hH₁
    have hP : 0 ≤ Real.pi := Real.pi_pos.le
    have HU : 2+((H:ℝ)^2)+Real.pi*(H:ℝ)^4/4 ≤ (4+Real.pi)*(H:ℝ)^4 := by
      nlinarith only [hp₂,hp₄,mul_nonneg hP (pow_nonneg hH'.le 4)]
    have Hmul := mul_le_mul_of_nonneg_right (show (h:ℝ)+1≤2*(h:ℝ) by linarith) HH
    rw [HE] at Hmul
    have HE₂ : (2*(h:ℝ))*(2*R/((H:ℝ)^2*(h:ℝ)*L)+1+(H:ℝ)^2/2+Real.pi*(H:ℝ)^4/8) =
        (4/L)*(R/(H:ℝ)^2)+(h:ℝ)*(2+(H:ℝ)^2+Real.pi*(H:ℝ)^4/4) := by
      field_simp [hH'.ne',h₀.ne',hL.ne']
      <;> ring
    rw [HE₂] at Hmul
    have HProd := mul_le_mul h₂ HU (by positivity) hH'.le
    have H₃ : (H:ℝ)*((4+Real.pi)*(H:ℝ)^4) = (4+Real.pi)*(H:ℝ)^5 := by ring
    rw [H₃] at HProd
    rw [HE] at HS
    have H₄ := HS.trans (Hmul.trans (add_le_add_left HProd _))
    simpa only [f,cycleE,mul_assoc,E] using H₄
  have HB : (N:ℝ)/R ≤ B := by
    push_cast at hEnd
    linarith only [hEnd,hx,div_nonneg zero_le_one hR.le,
      show ((N:ℝ)+1)/R=(N:ℝ)/R+1/R by ring]
  have HE := finite_fejer_arc_upper H N (by omega) f p σ E hp hσ hσ' hE HF
  have HS := finite_arc_normalized_error _ N H R σ p E B (by omega) hR hσ hσ' hp hp' hE HB hτ HE
  have HK : (H:ℝ)*E/R ≤ K/(H:ℝ)+K*(H:ℝ)^6/R := by
    have H : (H:ℝ)*E/R = (4/L)/(H:ℝ)+(4+Real.pi)*(H:ℝ)^6/R := by
      dsimp [E]
      field_simp [hL.ne',hR.ne',hH'.ne']
      <;> ring
    rw [H]
    have HK₁ : 4/L≤K := by dsimp [K]; linarith [Real.pi_pos]
    have HK₂ : 4+Real.pi≤K := by dsimp [K]; linarith [show 0 ≤ 4/L by positivity]
    exact add_le_add (div_le_div_of_nonneg_right HK₁ hH'.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right HK₂ (by positivity)) hR.le)
  change ((range N).filter (fun j => Int.fract (f j) < p)).card/R ≤ _
  apply HS.trans
  gcongr

end ErdosT3
