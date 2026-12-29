import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022FermatContest.html
Q17. Closed cylinder area 2πr²+2πrh. Initial area300; radius doubled
area900. Find area if height alone doubled. -/
namespace LeanMathProofs.Range0501_0550.N0536
noncomputable def area (r h : ℝ) : ℝ := 2*Real.pi*r^2+2*Real.pi*r*h
theorem doubled_height (r h : ℝ) (_hr : 0<r) (_hh : 0<h)
    (h1 : area r h=300) (h2 : area (2*r) h=900) : area r (2*h)=450 := by
  unfold area at *
  nlinarith
#print axioms doubled_height
end LeanMathProofs.Range0501_0550.N0536
