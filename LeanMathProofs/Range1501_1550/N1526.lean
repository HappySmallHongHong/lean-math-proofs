import Mathlib

namespace LeanMathProofs.Range1501_1550.N1526

/-- false denotes A and true denotes B. -/
def word : ℕ → List Bool
  | 0 => [false,false,true]
  | n+1 => (word n).flatMap (fun x => if x then [false] else [false,false,true])

def bPositions (xs : List Bool) : List ℕ :=
  (xs.zipIdx).filterMap (fun (x,i) => if x then some (i+1) else none)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- first word is number 9, represented as word 8 by zero-based indexing. -/
theorem first_long_word :
    (word 8).length ≥ 2026 ∧ ∀ n : Fin 8, (word n).length < 2026 := by
  decide

theorem positions :
    (bPositions (word 8))[98]? = some 338 ∧
    (bPositions (word 8))[349]? = some 1194 := by
  decide

#print axioms first_long_word
#print axioms positions

end LeanMathProofs.Range1501_1550.N1526
