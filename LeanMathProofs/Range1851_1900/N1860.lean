import Mathlib
/-! Stevanović DML17 64–69 Eqs4–6, Prop3.1 printed p68. Exact normalized complete bipartite×balanced multipartite ratio equation, reduction to quadratic and Pell discriminant, both displayed witness families; spectral formulas are source premises. -/
namespace LeanMathProofs.Range1851_1900.N1860
noncomputable def rate (p q n : ℝ) := (2*Real.sqrt (p*q)/(p+q))*(2-2/n)
theorem quadratic (x n : ℝ) (hx : 0<x) (hn : 0<n) :
    rate (x^2) 1 n=1 ↔ n*x^2-4*(n-1)*x+n=0 := by
  unfold rate
  rw [mul_one,Real.sqrt_sq (le_of_lt hx)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith
theorem discriminant_pell (n m : ℤ) :
    (4*(n-1))^2-4*n^2=4*m^2 ↔ (3*n-4)^2-3*m^2=4 := by constructor <;> intro h <;> nlinarith
theorem witness1 (s : ℝ) (hs : 0<s) : rate (9*s) s 6 = 1 := by
  unfold rate
  rw [show 9*s*s=(3*s)^2 by ring,Real.sqrt_sq (by positivity)]
  field_simp
  ring
theorem witness2 (s : ℝ) (hs : 0<s) : rate (121*s) (9*s) 66 = 1 := by
  unfold rate
  rw [show 121*s*(9*s)=(33*s)^2 by ring,Real.sqrt_sq (by positivity)]
  field_simp
  ring
#print axioms LeanMathProofs.Range1851_1900.N1860.quadratic
#print axioms LeanMathProofs.Range1851_1900.N1860.discriminant_pell
#print axioms LeanMathProofs.Range1851_1900.N1860.witness1
#print axioms LeanMathProofs.Range1851_1900.N1860.witness2
end LeanMathProofs.Range1851_1900.N1860
