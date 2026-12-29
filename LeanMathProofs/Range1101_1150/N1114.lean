import Mathlib.Tactic
/-! CMS COMC 2008 A8, exam p.2.
https://cms.math.ca/wp-content/uploads/2024/06/comc2008-exam-en.pdf#page=2
Classify every integer parameter admitting a positive integer root, and sum distinct parameters. -/
namespace LeanMathProofs.Range1101_1150.N1114
open Finset
def eligible (r:ℤ) : Prop := ∃ x:ℤ,0<x ∧ x^3-r*x+r+11=0
theorem classification (r:ℤ) : eligible r ↔
    r=19 ∨ r=25 ∨ r=34 ∨ r=59 ∨ r=184 := by
  constructor
  · rintro ⟨x,hx,h⟩
    have h2 : 2≤x := by
      by_contra! hlt
      have he : x=1 := by omega
      subst x
      norm_num at h
    have he : (r-(x^2+x+1))*(x-1)=12 := by nlinarith
    have hpos : 0<r-(x^2+x+1) := by
      apply (mul_pos_iff_of_pos_right (by omega : 0<x-1)).mp
      rw [he]
      norm_num
    have hx' : x≤13 := by
      have hpp : 1≤r-(x^2+x+1) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hpp) (show 0≤x-1 by omega)]
    interval_cases x <;> norm_num at h ⊢ <;> omega
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨7,by decide,by decide⟩
    · exact ⟨13,by decide,by decide⟩
def parameters : Finset ℤ := {19,25,34,59,184}
theorem exact_set (r:ℤ) : r∈parameters ↔ eligible r := by
  rw [classification]
  simp [parameters]
theorem answer : (∑ r∈parameters,r)=321 := by decide
#print axioms classification
#print axioms exact_set
#print axioms answer
end LeanMathProofs.Range1101_1150.N1114
