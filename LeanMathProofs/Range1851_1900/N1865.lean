import Mathlib
/-! DML16 127–134 Theorem4.1 printed p130. Actual shortest-path first-step travel operation on odd cycle C5, exhaustive associative triples iff four source conditions; no general geodetic graph theorem. -/
namespace LeanMathProofs.Range1851_1900.N1865
def step (a b : Fin 5) : Fin 5 :=
  if a=b then a else if (b.val+5-a.val)%5 ≤ 2 then
    ⟨(a.val+1)%5,by omega⟩ else ⟨(a.val+4)%5,by omega⟩
def adj (a b : Fin 5) : Prop := (a.val+1)%5=b.val ∨ (b.val+1)%5=a.val
theorem source_condition (a b c : Fin 5) :
    step (step a b) c = step a (step b c) ↔
    a=b ∨ a=step b c ∨ c=step a b ∨ (adj a b ∧ step a c=step b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> unfold adj <;> decide
theorem not_all_associative :
    step (step 0 2) 4 ≠ step 0 (step 2 4) := by decide
theorem shortest_step (a b : Fin 5) (h : a≠b) : adj a (step a b) := by
  fin_cases a <;> fin_cases b <;> simp_all [adj] <;> decide
#print axioms LeanMathProofs.Range1851_1900.N1865.source_condition
#print axioms LeanMathProofs.Range1851_1900.N1865.not_all_associative
#print axioms LeanMathProofs.Range1851_1900.N1865.shortest_step
end LeanMathProofs.Range1851_1900.N1865
