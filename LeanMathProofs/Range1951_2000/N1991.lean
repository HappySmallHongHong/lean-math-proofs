import Mathlib
/-! Paul Barry, EJC33(4) (2026) P4.29, Definition3 pp5–6, Example4 and Proposition5 p6. Exact limited scope: Executable coefficient convolution for g=1/(1−x), f1=x(1+x)/(1−x), f2=x/(1−x²), exact first 5×5 matrix and finite lower triangularity. General rational algebra of two aerated generating fractions whenever denominator nonzero; no formal infinite series group theorem. -/
namespace LeanMathProofs.Range1951_2000.N1991

def conv (a b:ℕ→ℕ) (n:ℕ) := ((List.range (n+1)).map fun i=>a i*b (n-i)).sum
def powSeries (a:ℕ→ℕ) : ℕ→ℕ→ℕ
| 0=>fun n=>if n=0 then 1 else 0
| k+1=>conv a (powSeries a k)
def f1 (n:ℕ) := if n=0 then 0 else if n=1 then 1 else 2
def xf2 (n:ℕ) := if n≥2 ∧ n%2=0 then 1 else 0
def base (n:ℕ) := if n=0 then 1 else 1
def mat (n k:ℕ) := conv (if k%2=0 then base else conv base f1) (powSeries xf2 (k/2)) n
theorem printed_matrix : (List.range 5).map (fun n=>(List.range 5).map (mat n))=
 [[1,0,0,0,0],[1,1,0,0,0],[1,3,1,0,0],[1,5,1,1,0],[1,7,2,3,1]] := by decide
theorem finite_triangular : (List.range 5).all (fun n=>((List.range 5).drop (n+1)).all (fun k=>mat n k=0))=true := by decide
theorem bivariate_algebra (g f1 f2 x y:ℚ) (h:1-y^2*x*f2≠0) :
 g/(1-y^2*x*f2)+y*g*f1/(1-y^2*x*f2)=g*(1+y*f1)/(1-y^2*x*f2) := by field_simp;ring

#print axioms LeanMathProofs.Range1951_2000.N1991.printed_matrix
#print axioms LeanMathProofs.Range1951_2000.N1991.finite_triangular
#print axioms LeanMathProofs.Range1951_2000.N1991.bivariate_algebra
end LeanMathProofs.Range1951_2000.N1991
