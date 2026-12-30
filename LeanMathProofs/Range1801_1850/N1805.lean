import Mathlib
/-! Slilaty JCMCC128-12 Propositions3.2/3.4 PDF p6–7:
K4 six tribonds, sign conditions with two/three balanced doubleton
bond pairs, normalized ad=+1, exact unique/no pre-orientation. -/
namespace LeanMathProofs.Range1801_1850.N1805
def sign (b : Bool) : Int := if b then 1 else -1
def tri (x y z : Int) : Bool := (x==0 && y==0 && z==0) ||
  ([x,y,z].contains 1 && [x,y,z].contains (-1))
def first (a b c d : Bool) : Bool :=
  tri (sign a) (sign b) 0 && tri (sign a) (sign c) 0 &&
  tri (sign a) (sign d) (-1) && tri (sign b) (sign c) 1 &&
  tri (sign b) (sign d) 0 && tri (sign c) (sign d) 0
def second (a b c d : Bool) : Bool :=
  tri (sign a) (sign b) 0 && tri (sign a) (sign c) 0 &&
  tri (sign a) (sign d) 0 && tri (sign b) (sign c) 0 &&
  tri (sign b) (sign d) 0 && tri (sign c) (sign d) 0
theorem unique_normalized (a b c d : Bool) :
    first a b c d=true ↔ a=true ∧ b=false ∧ c=false ∧ d=true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem no_orientation (a b c d : Bool) : second a b c d=false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem witness : first true false false true=true := by decide
#print axioms LeanMathProofs.Range1801_1850.N1805.unique_normalized
#print axioms LeanMathProofs.Range1801_1850.N1805.no_orientation
#print axioms LeanMathProofs.Range1801_1850.N1805.witness
end LeanMathProofs.Range1801_1850.N1805
