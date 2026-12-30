import Mathlib
/-! Gao, DML14 (2024), Lemma2.5 proof p40. Exact local ISI edge switch expression; factor difference in branch imbalance, real positive degree assumptions; no global optimal-tree theorem. -/
namespace LeanMathProofs.Range1901_1950.N1920
def f (x y : ℚ) : ℚ := x*y/(x+y)
def before (a b d : ℚ) := a*f (a+1) 1 + b*f (b+1) 1 + f (a+1) d + f (b+1) d
def after (a b d : ℚ) := (a-1)*f a 1 + (b+1)*f (b+2) 1 + f a d + f (b+2) d
theorem balance (b d : ℚ) : before (b+1) b d = after (b+1) b d := by unfold before after; ring_nf
-- Source expansion written by separating leaf contributions and hub contributions.
theorem difference_formula (a b d : ℚ) (ha : 0<a) (hb : 0<b) (hd : 0<d) :
 before a b d - after a b d = (a-b-1)* (2*(a+b+4)/((a+1)*(a+2)*(b+2)*(b+3)) - d^2*(a+b+2*d+2)/((a+d)*(a+d+1)*(b+d+1)*(b+d+2))) := by
 unfold before after f
 have h1 : a+1 ≠ 0 := by positivity
 have h2 : a+2 ≠ 0 := by positivity
 have h3 : b+1 ≠ 0 := by positivity
 have h4 : b+2 ≠ 0 := by positivity
 have h5 : b+3 ≠ 0 := by positivity
 have h6 : a+d ≠ 0 := by positivity
 have h7 : a+d+1 ≠ 0 := by positivity
 have h8 : b+d+1 ≠ 0 := by positivity
 have h9 : b+d+2 ≠ 0 := by positivity
 field_simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,show a+1+1=a+2 by ring,show b+1+1=b+2 by ring,show b+2+1=b+3 by ring,show a+1+d=a+d+1 by ring,show b+1+d=b+d+1 by ring,show b+2+d=b+d+2 by ring]
 ring
 theorem witness : before 4 1 5 < after 4 1 5 := by norm_num [before, after, f]
#print axioms LeanMathProofs.Range1901_1950.N1920.balance
#print axioms LeanMathProofs.Range1901_1950.N1920.difference_formula
#print axioms LeanMathProofs.Range1901_1950.N1920.witness
end LeanMathProofs.Range1901_1950.N1920
