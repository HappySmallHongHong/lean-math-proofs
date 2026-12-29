import Mathlib.Tactic
namespace LeanMathProofs.Range1151_1200.N1189
/-- The extras above 81 of each color are at most 21,15,7,7 respectively.
Each tuple represents exactly one multiset of rods. -/
def extras : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 22).flatMap fun a => (List.range 16).flatMap fun b =>
  (List.range 8).flatMap fun c => (List.range 8).filterMap fun d =>
    if 3*a+4*b+8*c+9*d=63 then some (a,b,c,d) else none
theorem bounds (a b c d : ℕ)
    (h : 3*(81+a)+4*(81+b)+8*(81+c)+9*(81+d)=2007) :
    a<22 ∧ b<16 ∧ c<8 ∧ d<8 ∧ 3*a+4*b+8*c+9*d=63 := by omega
theorem exact_mem (a b c d : ℕ) :
    (a,b,c,d) ∈ extras ↔ 3*(81+a)+4*(81+b)+8*(81+c)+9*(81+d)=2007 := by
  simp [extras, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.mem_def]
  constructor
  · intro h
    omega
  · intro h
    exact bounds a b c d h
theorem solution : extras.length=82 := by decide
theorem no_duplicates : extras.Nodup := by decide
#print axioms exact_mem
#print axioms solution
#print axioms no_duplicates
end LeanMathProofs.Range1151_1200.N1189
