import Mathlib
/-! Fritz Schweiger, INTEGERS26 (2026) A138, Theorem1 pp4–5. Exact limited scope: Exact rational polynomial elimination identities for the three displayed CT/CR conditions in Theorem1, with nonzero μ in case1 (positive source parameters), and all three explicit source rational solutions. No dynamical invariant-measure theorem formalized. -/
namespace LeanMathProofs.Range1951_2000.N1983

def CT (l m n:ℚ) := l*m+m-l*n-3*l
def CR1 (l m n:ℚ) := l*m*n+3*l*m+12*m-9*n-27
def CR2 (l m n:ℚ) := l*m*n-9
def CR3 (l m n:ℚ) := 4*l*n-m*n-l*m*n+3*l+3
theorem elim1 (l m n:ℚ) (h:CT l m n=0) (h1:CR1 l m n=0) (hm:m≠0) :
 l^2*m+l*(m+3)-9=0 := by
  unfold CT CR1 at *;have e : m*(l^2*m+l*(m+3)-9)=0 := by
    linear_combination (l*m-9)*h+l*h1
  exact (mul_eq_zero.mp e).resolve_left hm
theorem elim2 (l m n:ℚ) (h:CT l m n=0) (h2:CR2 l m n=0) :
 m^2*n+9*m-9*n-27=0 := by
  unfold CT CR2 at *
  linear_combination m*n*h+(m-n-3)*h2*(-1)
theorem elim3 (l m n:ℚ) (h:CT l m n=0) (h3:CR3 l m n=0) :
 l*n^2-l*n-3*l-3=0 := by
  unfold CT CR3 at *
  linear_combination -n*h-h3
theorem solutions : CT (3/4) (36/7) 9=0 ∧ CR1 (3/4) (36/7) 9=0 ∧ CT 3 3 1=0 ∧ CR2 3 3 1=0 ∧ CT (27/13) (153/40) (8/3)=0 ∧ CR3 (27/13) (153/40) (8/3)=0 := by norm_num [CT,CR1,CR2,CR3]

#print axioms LeanMathProofs.Range1951_2000.N1983.elim1
#print axioms LeanMathProofs.Range1951_2000.N1983.elim2
#print axioms LeanMathProofs.Range1951_2000.N1983.elim3
#print axioms LeanMathProofs.Range1951_2000.N1983.solutions
end LeanMathProofs.Range1951_2000.N1983
