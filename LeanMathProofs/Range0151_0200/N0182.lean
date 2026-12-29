import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! A. Kyriakis, Collection of inequalities involving log function,
EJMAA 13(2) (2025), Theorem 2.8, Eq. (8).
https://journals.ekb.eg/article_453268_174a308bb8afa124c0d9e27a85e7130a.pdf#page=3
-/
namespace LeanMathProofs.Range0151_0200.N0182

theorem solution (x : ℝ) (hx : 0≤x) :
    2*x*(x-Real.arctan x)≤x^2*Real.log (x^2+1) := by
  let F : ℝ → ℝ := fun u => u*Real.log (u^2+1)-2*u+2*Real.arctan u
  let G : ℝ → ℝ := fun u => Real.log (u^2+1)
  have hd (u : ℝ) : HasDerivAt F (G u) u := by
    have hD : 0<u^2+1 := by positivity
    have h1 := ((hasDerivAt_pow 2 u).add_const 1).log hD.ne'
    have h2 := (hasDerivAt_id u).mul h1
    have h3 := (hasDerivAt_id u).const_mul (2:ℝ)
    have h4 := (Real.hasDerivAt_arctan u).const_mul (2:ℝ)
    convert (h2.sub h3).add h4 using 1
    simp [G]
    rw [add_comm 1 (u^2)]
    field_simp [hD.ne']
    ring
  have hmo : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Ici _) ?_ ?_ ?_
    · intro u _
      exact (hd u).continuousAt.continuousWithinAt
    · intro u _
      exact (hd u).hasDerivWithinAt
    · intro u _
      exact Real.log_nonneg (by nlinarith [sq_nonneg u])
  have h := hmo (show (0:ℝ) ∈ Set.Ici 0 by simp) hx hx
  dsimp [F] at h
  norm_num at h
  have hp := mul_nonneg hx h
  nlinarith only [hp]
#print axioms solution
end LeanMathProofs.Range0151_0200.N0182
