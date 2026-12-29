import Mathlib
namespace LeanMathProofs.Range1601_1650.N1622
/- Ceresuela et al., EJGTA 2026 Proposition 4.1 Eq.8: noncommutative
mixed adjacency polynomial through length three, scalar interpreted as
a ring coefficient; evaluation before all-ones graph relation. -/
variable {A : Type*} [Ring A]
def p2 (r x y : A) := (x+y)*x-r
def q2 (x y : A) := (x+y)*y
def p3 (r x y : A) := (p2 r x y+q2 x y)*x-(r-1)*x-r*y
def q3 (r x y : A) := (p2 r x y+q2 x y)*y

theorem third_polynomial_sum (r x y : A) :
    1+x+y+p2 r x y+q2 x y+p3 r x y+q3 r x y =
      (x+y)^3+(x+y)^2+(1-2*r)*(x+y)+x+(1-r) := by
  simp only [p3, q3, p2, q2]
  noncomm_ring

theorem third_moore_identity (r x y J : A)
    (h : 1+x+y+p2 r x y+q2 x y+p3 r x y+q3 r x y = J) :
    (x+y)^3+(x+y)^2+(1-2*r)*(x+y)+x+(1-r) = J :=
  (third_polynomial_sum r x y).symm.trans h

#print axioms third_polynomial_sum
#print axioms third_moore_identity
end LeanMathProofs.Range1601_1650.N1622
