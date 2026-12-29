import Mathlib

namespace LeanMathProofs.Range1551_1600.N1585

/-- Row increments are single units and column increments are double units.
The nine equalities are the nine entries in the original final table. -/
def realizes (r1 r2 r3 c1 c2 c3 : ℕ) : Prop :=
  r1+2*c1=7 ∧ r1+2*c2=1 ∧ r1+2*c3=5 ∧
  r2+2*c1=9 ∧ r2+2*c2=3 ∧ r2+2*c3=7 ∧
  r3+2*c1=8 ∧ r3+2*c2=2 ∧ r3+2*c3=6

theorem unique_counts (r1 r2 r3 c1 c2 c3 : ℕ) (h : realizes r1 r2 r3 c1 c2 c3) :
    r1=1 ∧ r2=3 ∧ r3=2 ∧ c1=3 ∧ c2=0 ∧ c3=2 ∧
    r1+r2+r3+c1+c2+c3=11 := by
  unfold realizes at h
  omega

theorem witness : realizes 1 3 2 3 0 2 := by norm_num [realizes]

#print axioms unique_counts
#print axioms witness

end LeanMathProofs.Range1551_1600.N1585
