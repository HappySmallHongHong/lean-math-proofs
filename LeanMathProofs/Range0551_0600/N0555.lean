import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Axioms 15(6), 389 (2026), DOI 10.3390/axioms15060389,
   Theorem 5 in terms of its exact source root (equation 10). -/
namespace LeanMathProofs.Range0551_0600.N0555
theorem exact_gap {x y : ℝ} (hy : 0<y) (hx : x=y-y^3/3) :
    2-((x/y)^2+x/(y/(1+y^2)))=2*y^4/9 := by
  rw [hx]
  field_simp [hy.ne',show (1+y^2)≠0 by positivity]
  ring
theorem solution {x y : ℝ} (hy : 0<y) (_hy1 : y<1) (hx : x=y-y^3/3) :
    (x/y)^2+x/(y/(1+y^2))<2 := by
  have h := exact_gap hy hx
  have hpos : 0<2*y^4/9 := by positivity
  linarith
#print axioms exact_gap
#print axioms solution
end LeanMathProofs.Range0551_0600.N0555
