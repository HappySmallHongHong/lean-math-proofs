import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021FermatContest.html
Q22. Cone radius3, slant5 gives height4. Paint height2, leaving
an unpainted similar cone of half the radius and slant length.
Surface area formulas carry a common π factor; cancel it in the ratio. -/
namespace LeanMathProofs.Range0551_0600.N0596
def lateral (r s : ℚ) : ℚ := r*s
def total (r s : ℚ) : ℚ := r^2+lateral r s
def paintFrac : ℚ := (total 3 5-lateral (3/2) (5/2))/total 3 5
theorem height_iff (h : ℝ) : 0<h ∧ 3^2+h^2=5^2 ↔ h=4 := by
  constructor
  · rintro ⟨hh,he⟩
    have hz : (h-4)*(h+4)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with H|H <;> linarith
  · rintro rfl
    norm_num
theorem fraction : paintFrac=27/32 := by norm_num [paintFrac,total,lateral]
theorem answer : paintFrac=(27:ℚ)/32 ∧ Nat.Coprime 27 32 ∧ 27+32=59 := by
  exact ⟨fraction,by decide,by decide⟩
#print axioms height_iff
#print axioms fraction
#print axioms answer
end LeanMathProofs.Range0551_0600.N0596
