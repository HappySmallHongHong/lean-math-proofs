import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2017/2017FermatContest.pdf#page=4
Q17. Rectangular prism formed from 144 unit cubes. Integer side lengths
positive, base perimeter20. Normalize base side a≤b. Classify heights. -/
namespace LeanMathProofs.Range0651_0700.N0651
def feasible (h : ℕ) : Prop :=
  ∃ a b : ℕ, 0<a ∧ a≤b ∧ a+b=10 ∧ a*b*h=144
theorem height_iff (h : ℕ) : feasible h ↔ h=6 ∨ h=9 ∨ h=16 := by
  constructor
  · rintro ⟨a,b,ha,hab,hs,hprod⟩
    have hA : a≤5 := by omega
    interval_cases a
    · have : b=9 := by omega
      rw [this] at hprod
      omega
    · have : b=8 := by omega
      rw [this] at hprod
      omega
    · have : b=7 := by omega
      rw [this] at hprod
      omega
    · have : b=6 := by omega
      rw [this] at hprod
      omega
    · have : b=5 := by omega
      rw [this] at hprod
      omega
  · rintro (rfl|rfl|rfl)
    · exact ⟨4,6,by decide⟩
    · exact ⟨2,8,by decide⟩
    · exact ⟨1,9,by decide⟩
theorem answer : 6+9+16=31 := by decide
#print axioms height_iff
#print axioms answer
end LeanMathProofs.Range0651_0700.N0651
