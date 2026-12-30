import Mathlib
/-! Givens et al. INTEGERS 26A A11 Rules 1–3 and Proposition1 p8–10. Three admissible ordered square/triangle shapes, exact parity transition, reversal, finite source word. No continued-fraction geometric theorem. -/
namespace LeanMathProofs.Range1851_1900.N1851
inductive Pair where
 | ts | st | tt deriving DecidableEq, Repr
def rev : Pair → Pair
 | .ts => .st | .st => .ts | .tt => .tt
def step (r : ℕ) : Pair → Pair
 | .ts => .st
 | .st => if r%2=0 then .ts else .tt
 | .tt => if r%2=0 then .tt else .ts
theorem reverse_step (r : ℕ) (p : Pair) :
    step r (rev (step r p)) = rev p := by
  cases p <;> by_cases h:r%2=0 <;> simp [step,rev,h]
theorem rev_involutive (p : Pair) : rev (rev p)=p := by cases p <;> rfl
def run : List ℕ → Pair → Pair
 | [], p => p
 | r::rs,p => run rs (step r p)
theorem run_append (a b : List ℕ) (p : Pair) :
    run (a++b) p = run b (run a p) := by induction a generalizing p with
  | nil => rfl
  | cons r rs ih => simp [run,ih]
theorem reverse_word (rs : List ℕ) (p : Pair) :
    run rs.reverse (rev (run rs p)) = rev p := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.reverse_cons,run_append,run]
    rw [ih,reverse_step]
theorem source_example : run [5,1,1,1,10] Pair.ts = Pair.ts := by decide
#print axioms LeanMathProofs.Range1851_1900.N1851.reverse_step
#print axioms LeanMathProofs.Range1851_1900.N1851.rev_involutive
#print axioms LeanMathProofs.Range1851_1900.N1851.run_append
#print axioms LeanMathProofs.Range1851_1900.N1851.reverse_word
#print axioms LeanMathProofs.Range1851_1900.N1851.source_example
end LeanMathProofs.Range1851_1900.N1851
