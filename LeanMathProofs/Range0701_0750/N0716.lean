import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
/-! CEMC 2025 Fryer Q4(b). The perimeter of parallelogram with vertices
(0,0),(7,0),(9,4),(2,4) is described by the four boundary segments.
The nonzero triangle condition for base CD is y≠4. -/
namespace LeanMathProofs.Range0701_0750.N0716
def points : List (ℕ × ℕ) :=
  ((List.range 8).map fun x => (x,0)) ++
  [(1,2),(8,2)] ++ ((List.range 8).map fun x => (x+2,4))
def perimeter (x y : ℕ) : Prop :=
  y≤4 ∧ y≤2*x ∧ 2*x≤y+14 ∧ (y=0 ∨ y=4 ∨ y=2*x ∨ 2*x=y+14)
theorem perimeter_exact (x y : ℕ) : (x,y)∈points ↔ perimeter x y := by
  have hb : points.all (fun p => decide (p.1≤9 ∧ p.2≤4)) = true := by decide
  have hb' (h : (x,y)∈points) : x≤9 ∧ y≤4 := by
    exact of_decide_eq_true (List.all_eq_true.mp hb (x,y) h)
  by_cases hx : x≤9
  · by_cases hy : y≤4
    · interval_cases x <;> interval_cases y <;> unfold perimeter <;> decide
    · constructor
      · intro h
        exact False.elim (hy (hb' h).2)
      · intro h
        exact False.elim (hy h.1)
  · constructor
    · intro h
      exact False.elim (hx (hb' h).1)
    · intro h
      unfold perimeter at h
      omega
theorem nodup : points.Nodup := by decide
def admissible := points.filter fun p => p.2 != 4
theorem admissible_exact (x y : ℕ) : (x,y)∈admissible ↔ perimeter x y ∧ y≠4 := by
  simp [admissible,perimeter_exact]
theorem answer : admissible.length=10 := by decide
#print axioms perimeter_exact
#print axioms nodup
#print axioms admissible_exact
#print axioms answer
end LeanMathProofs.Range0701_0750.N0716
