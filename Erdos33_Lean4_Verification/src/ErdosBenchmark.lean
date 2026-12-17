import ErdosAlgebraicOpt

namespace ErdosT3

open Filter

theorem optimum_below_reference_cost :
    ∃ r : ℝ, (4:ℝ)/3<r ∧ r<27/20 ∧ optPoly r=0 ∧
      limsup (SquareResidual.realRatio r) atTop = SquareResidual.constant r ∧
      SquareResidual.constant r < SquareResidual.referenceCost := by
  obtain ⟨r,hl,hr,hz,_,_,_,hc⟩ := algebraic_construction
  have H := optPoly_cost_strict r (27/20) (by linarith) (by norm_num) hz hr.ne'
  exact ⟨r,hl,hr,hz,hc,H.trans (SquareResidual.reference_cost_comparison.1.trans
    SquareResidual.reference_cost_comparison.2)⟩

theorem optimum_root_interval (r : ℝ) (hr : 1<r) (hz : optPoly r=0) :
    (1349034456561/1000000000000 : ℝ) < r ∧ r < 1349034456562/1000000000000 := by
  let l : ℝ := 1349034456561/1000000000000
  let u : ℝ := 1349034456562/1000000000000
  have hl : 1<l := by norm_num [l]
  have hu : 1<u := by norm_num [u]
  have hlz : optPoly l < 0 := by norm_num [optPoly,l]
  have huz : 0 < optPoly u := by norm_num [optPoly,u]
  refine ⟨?_,?_⟩
  · by_contra! h
    have H := optPoly_strictMono.monotoneOn hr hl h
    linarith
  · by_contra! h
    have H := optPoly_strictMono.monotoneOn hu hr h
    linarith

#print axioms optimum_below_reference_cost
#print axioms optimum_root_interval
end ErdosT3
