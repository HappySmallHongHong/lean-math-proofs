import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0698
abbrev Roll := Fin 6 × Fin 8
def winsM (r : Roll) : Bool := r.1.val < r.2.val
def tie (r : Roll) : Bool := r.1.val == r.2.val
def finalWinsM (r : Roll × Roll) : Bool := winsM r.1 || (tie r.1 && winsM r.2)
theorem counts : (Finset.univ.filter (fun r : Roll => winsM r)).card = 27 ∧
    (Finset.univ.filter (fun r : Roll => tie r)).card = 6 := by decide +kernel
theorem finalCount : (Finset.univ.filter (fun r : Roll × Roll => finalWinsM r)).card = 1458 := by
  decide +kernel
theorem odds : let c := (Finset.univ.filter (fun r : Roll × Roll => finalWinsM r)).card
    (c:ℚ)/((48:ℚ)^2-c)=81/47 ∧ c > 48^2-c := by
  dsimp only
  rw [finalCount]
  norm_num
#print axioms counts
#print axioms finalCount
#print axioms odds
end LeanMathProofs.Range0651_0700.N0698
