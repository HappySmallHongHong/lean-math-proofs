import Mathlib

namespace LeanMathProofs.Range1551_1600.N1590

theorem minimal_perimeter (a b : ℕ) (h1 : 0<a) (h2 : 0<b)
    (hp : 7 ∣ 2*(a+b)) (ha : 9 ∣ a*b) : 28 ≤ 2*(a+b) := by
  by_contra! ht
  have hs : a+b=7 := by omega
  have hbnd : a≤6 := by omega
  interval_cases a <;> omega

theorem witness : ∃ a b : ℕ, 0<a ∧ 0<b ∧ 7 ∣ 2*(a+b) ∧
    9 ∣ a*b ∧ 2*(a+b)=28 := by
  exact ⟨5,9,by decide⟩

#print axioms minimal_perimeter
#print axioms witness

end LeanMathProofs.Range1551_1600.N1590
