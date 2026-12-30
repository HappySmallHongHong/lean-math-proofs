import Mathlib
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1962
open BigOperators

/-! HMMT November 2026 Guts Q30. All polynomials through total degree four by monomial coefficient representation. -/
def p (a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 x y:ℝ):ℝ := a00*x^0*y^0 + a01*x^0*y^1 + a02*x^0*y^2 + a03*x^0*y^3 + a04*x^0*y^4 + a10*x^1*y^0 + a11*x^1*y^1 + a12*x^1*y^2 + a13*x^1*y^3 + a20*x^2*y^0 + a21*x^2*y^1 + a22*x^2*y^2 + a30*x^3*y^0 + a31*x^3*y^1 + a40*x^4*y^0
theorem answer (a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40:ℝ)
 (h0: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 4 1=4)
 (h1: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 4 2=8)
 (h2: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 3 1=3)
 (h3: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 3 2=5)
 (h4: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 3 3=9)
 (h5: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 2 1=2)
 (h6: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 2 2=3)
 (h7: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 2 3=5)
 (h8: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 2 4=9)
 (h9: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 1 1=0)
 (h10: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 1 2=1)
 (h11: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 1 3=2)
 (h12: p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 1 4=2) : p a00 a01 a02 a03 a04 a10 a11 a12 a13 a20 a21 a22 a30 a31 a40 4 4=30 := by
 unfold p at *
 linear_combination (-2)*h0 + (3)*h1 + (9)*h2 + (-18)*h3 + (9)*h4 + (-12)*h5 + (27)*h6 + (-18)*h7 + (3)*h8 + (5)*h9 + (-12)*h10 + (9)*h11 + (-2)*h12

#print axioms answer
end LeanMathProofs.Range1951_2000.N1962
