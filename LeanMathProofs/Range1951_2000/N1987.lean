import Mathlib
/-! Yutaro Matsuno, INTEGERS26 (2026) A156, Theorem2 pp3–4. Exact limited scope: Exact symbolic coefficients through degree3 of negative exponential generating identity using source q1,q2,q3: ψ1,ψ2,ψ3 polynomials for arbitrary rational variables; nontrivial evaluated certificate. No unrestricted formal-power-series identity or p-adic congruence claim. -/
namespace LeanMathProofs.Range1951_2000.N1987

-- Theorem 2 truncated exponential generating identity through degree 3.
def q1 (a:ℚ) := -a
def q2 (a b:ℚ) := -a+b/2
def q3 (a b c:ℚ) := -a+b/2-c/3
def psi1 (a:ℚ) := a
def psi2 (a b:ℚ) := 2*a-b-a^2
def psi3 (a b c:ℚ) := 6*a-3*b+2*c-6*a^2+3*a*b+a^3
theorem coefficients1 (a:ℚ) : -q1 a=psi1 a := by unfold q1 psi1;ring
theorem coefficients2 (a b:ℚ) : -(q2 a b+(q1 a)^2/2)=psi2 a b/2 := by unfold q1 q2 psi2;ring
theorem coefficients3 (a b c:ℚ) : -(q3 a b c+q1 a*q2 a b+(q1 a)^3/6)=psi3 a b c/6 := by unfold q1 q2 q3 psi3;ring
theorem supports : psi1 3=3 ∧ psi2 3 4= -7 ∧ psi3 3 4 5=25 := by norm_num [psi1,psi2,psi3]

#print axioms LeanMathProofs.Range1951_2000.N1987.coefficients1
#print axioms LeanMathProofs.Range1951_2000.N1987.coefficients2
#print axioms LeanMathProofs.Range1951_2000.N1987.coefficients3
#print axioms LeanMathProofs.Range1951_2000.N1987.supports
end LeanMathProofs.Range1951_2000.N1987
