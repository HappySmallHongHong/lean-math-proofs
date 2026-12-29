import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019FermatContest.html
Q15. Four spots filled red/green. True means green. At most three
green balls and at most six red; identical colors only distinguish
the color string. Number of admissible ordered arrangements. -/
namespace LeanMathProofs.Range0651_0700.N0657
abbrev Arrangement := Fin 4 → Bool
def greens (a : Arrangement) := (Finset.univ.filter (fun i => a i=true)).card
def reds (a : Arrangement) := (Finset.univ.filter (fun i => a i=false)).card
def arrangements : Finset Arrangement :=
  Finset.univ.filter (fun a => greens a≤3 ∧ reds a≤6)
theorem membership (a : Arrangement) : a∈arrangements ↔ greens a≤3 ∧ reds a≤6 := by
  simp [arrangements]
set_option maxRecDepth 10000 in
theorem answer : arrangements.card=15 := by decide
#print axioms membership
#print axioms answer
end LeanMathProofs.Range0651_0700.N0657
