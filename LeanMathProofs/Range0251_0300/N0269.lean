import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
open Finset
namespace LeanMathProofs.Range0251_0300.N0269
def oddSum (a k : ℕ) : ℕ := ∑ i ∈ range k, (2*(a+i)+1)
private theorem oddSum_eq (a k : ℕ) : oddSum a k=k*(2*a+k) := by
  induction k with
  | zero => simp [oddSum]
  | succ k ih =>
    unfold oddSum at *
    rw [Finset.sum_range_succ,ih]
    ring
def good (n : ℕ) : Prop :=
  Even n ∧ n<400 ∧ ∃ f : Fin 6 → ℕ×ℕ, Function.Injective f ∧
    ∀ i, 0<(f i).2 ∧ oddSum (f i).1 (f i).2=n
theorem solution : ∃ a b c : ℕ, a<b ∧ b<c ∧ good a ∧ good b ∧ good c := by
  refine ⟨240,288,336,by decide,by decide,?_,?_,?_⟩
  · refine ⟨by decide,by decide,fun i => ![(4,12),(7,10),(11,8),(17,6),(28,4),(59,2)] i,?_,?_⟩
    · decide
    · intro i
      rw [oddSum_eq]
      fin_cases i <;> decide
  · refine ⟨by decide,by decide,fun i => ![(1,16),(6,12),(14,8),(21,6),(34,4),(71,2)] i,?_,?_⟩
    · decide
    · intro i
      rw [oddSum_eq]
      fin_cases i <;> decide
  · refine ⟨by decide,by decide,fun i => ![(5,14),(8,12),(17,8),(25,6),(40,4),(83,2)] i,?_,?_⟩
    · decide
    · intro i
      rw [oddSum_eq]
      fin_cases i <;> decide
#print axioms solution
end LeanMathProofs.Range0251_0300.N0269
