import Mathlib
/-! Chan INTEGERS26A A5 p4 Eq1–2. Modular hyperbola close-point discriminant equivalence over any field with char≠2 and invertible shifts; witness over ZMod7. No asymptotic or character-sum claim. -/
namespace LeanMathProofs.Range1851_1900.N1894
variable {K : Type*} [Field K]
theorem shift_quadratic (x y h k c : K) (hx : x≠0) (hc : x*y=c) :
    (x+h)*(y+k)=c ↔ k*x^2+h*c+h*k*x=0 := by
  constructor <;> intro H
  · linear_combination x*H-(x+h)*hc
  · apply (mul_left_cancel₀ hx)
    linear_combination H+(x+h)*hc
theorem discriminant (x h k c : K) (h2 : (2:K)≠0) (hk : k≠0) :
    k*x^2+h*c+h*k*x=0 ↔ (2*k*x+h*k)^2=h^2*k^2-4*h*k*c := by
  constructor
  · intro hq;linear_combination (4*k)*hq
  · intro hq
    have hz : (4*k)*(k*x^2+h*c+h*k*x)=0 := by linear_combination hq
    have hh : (4:K)≠0 := by convert mul_ne_zero h2 h2 using 1; norm_num
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hh hk)
theorem witness : (2:ZMod 7)*3=6 ∧ (2+1:ZMod 7)*(3+6)=6 := by decide
#print axioms LeanMathProofs.Range1851_1900.N1894.shift_quadratic
#print axioms LeanMathProofs.Range1851_1900.N1894.discriminant
#print axioms LeanMathProofs.Range1851_1900.N1894.witness
end LeanMathProofs.Range1851_1900.N1894
