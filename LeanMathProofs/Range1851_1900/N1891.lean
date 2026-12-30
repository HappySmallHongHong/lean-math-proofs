import Mathlib
/-! DML17 30–36 Theorem2.1 specialization q=1 printed p34. Algebraic equation for the stated radical generating function and coefficient recurrence from squaring; finite coefficient checks independent of general combinatorial kernel derivation. -/
namespace LeanMathProofs.Range1851_1900.N1891
def A (p : ℚ) := 1-2*p^2-2*p^3+p^4
def R (p : ℚ) := (1-p)*(1-p-2*p^2-2*p^3+p^4-p^5)
theorem radical_relation (p s F : ℚ) (hp : p≠0) (hs : s^2=R p)
    (hF : F=(A p-(1+p)*s)/(2*p)) :
    (A p-2*p*F)^2=(1+p)^2*R p := by
  rw [hF]
  have z : A p-2*p*((A p-(1+p)*s)/(2*p))=(1+p)*s := by field_simp
  rw [z,mul_pow,hs]
theorem polynomial_coefficients (p F : ℚ) :
    (A p-2*p*F)^2-(1+p)^2*R p =
      4*p^2*F^2 -4*p*(1-2*p^2-2*p^3+p^4)*F +
      ((A p)^2-(1+p)^2*R p) := by unfold A;ring
def F13 (p : ℚ) := p^3+p^4+2*p^5+3*p^6+6*p^7+11*p^8+21*p^9+41*p^10+80*p^11+159*p^12+318*p^13
theorem series_residual (p : ℚ) :
    (A p-2*p*F13 p)^2-(1+p)^2*R p =
      p^15*(404496*p^13+404496*p^12+304644*p^11+206064*p^10+131176*p^9+80936*p^8+
      49420*p^7+29192*p^6+18116*p^5+10824*p^4+6300*p^3+5508*p^2+5208*p+2564) := by
  unfold A R F13
  ring
#print axioms LeanMathProofs.Range1851_1900.N1891.radical_relation
#print axioms LeanMathProofs.Range1851_1900.N1891.polynomial_coefficients
#print axioms LeanMathProofs.Range1851_1900.N1891.series_residual
end LeanMathProofs.Range1851_1900.N1891
