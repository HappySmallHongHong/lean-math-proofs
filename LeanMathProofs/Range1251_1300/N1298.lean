import Mathlib.Tactic

namespace LeanMathProofs.Range1251_1300.N1298
-- Chan, Integers 25 (2025), A7, Lemmas 2 and 3, p.2.
theorem solution (x : ℤ) :
    (x % 3 = 1 → 3 ∣ x^2+x+1 ∧ ¬ 9 ∣ x^2+x+1) ∧
    (x % 3 = 2 → 3 ∣ x^2-x+1 ∧ ¬ 9 ∣ x^2-x+1) := by
  constructor
  · intro hx
    have e : x = 3*(x/3)+1 := by omega
    have eq : x^2+x+1 = 9*((x/3)^2+x/3)+3 := by
      calc
        _ = (3*(x/3)+1)^2+(3*(x/3)+1)+1 := congrArg (fun t : ℤ => t^2+t+1) e
        _ = _ := by ring
    constructor <;> rw [eq] <;> omega
  · intro hx
    have e : x = 3*(x/3)+2 := by omega
    have eq : x^2-x+1 = 9*((x/3)^2+x/3)+3 := by
      calc
        _ = (3*(x/3)+2)^2-(3*(x/3)+2)+1 := congrArg (fun t : ℤ => t^2-t+1) e
        _ = _ := by ring
    constructor <;> rw [eq] <;> omega
#print axioms solution
end LeanMathProofs.Range1251_1300.N1298
