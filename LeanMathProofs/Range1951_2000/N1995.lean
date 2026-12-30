import Mathlib
/-! Boris Shapiro, EJC33(4) (2026) P4.57, Proposition4 and Example6 pp4–5. Exact limited scope: Exact characterization of all rational zero-degree 4-vertex edge weights, actual source basis transposition actions (12),(34),(23), summed path action and matrix square3I, first four trace moments 0,6,0,18. No unrestricted irreducibility or general graph spectral theorem. -/
namespace LeanMathProofs.Range1951_2000.N1995

def degrees (a b c d e f:ℚ) := (a+b+c,a+d+e,b+d+f,c+e+f)
theorem zero_degree_iff (a b c d e f:ℚ) :
 degrees a b c d e f=(0,0,0,0) ↔ f=a ∧ e=b ∧ c= -a-b ∧ d= -a-b := by
 constructor
 · intro h;have h1:=congrArg Prod.fst h;have h2:=congrArg (fun p=>p.2.1) h;have h3:=congrArg (fun p=>p.2.2.1) h;have h4:=congrArg (fun p=>p.2.2.2) h
   simp [degrees] at h1 h2 h3 h4;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
 · rintro ⟨rfl,rfl,rfl,rfl⟩;unfold degrees;congr 1 <;> abel
-- Edge coordinates 12,13,14,23,24,34; actual transposition action.
def edgeWeights (a b:ℤ) : ℤ×ℤ×ℤ×ℤ×ℤ×ℤ := (a,b,-a-b,-a-b,b,a)
def swap12 (p:ℤ×ℤ×ℤ×ℤ×ℤ×ℤ) := (p.1,p.2.2.2.1,p.2.2.2.2.1,p.2.1,p.2.2.1,p.2.2.2.2.2)
def swap23 (p:ℤ×ℤ×ℤ×ℤ×ℤ×ℤ) := (p.2.1,p.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.2,p.2.2.2.2.1)
def swap34 (p:ℤ×ℤ×ℤ×ℤ×ℤ×ℤ) := (p.1,p.2.2.1,p.2.1,p.2.2.2.2.1,p.2.2.2.1,p.2.2.2.2.2)
theorem transposition12 (a b:ℤ) : swap12 (edgeWeights a b)=edgeWeights a (-a-b) := by
 simp [swap12,edgeWeights]
theorem transposition23 (a b:ℤ) : swap23 (edgeWeights a b)=edgeWeights b a := by
 simp [swap23,edgeWeights];omega
theorem transposition34 (a b:ℤ) : swap34 (edgeWeights a b)=edgeWeights a (-a-b) := by
 simp [swap34,edgeWeights]
theorem path_coeff (a b:ℤ) : (a+b+a,-a-b+a+(-a-b))=(2*a+b,-a-2*b) := by congr 1 <;> omega
def A : Matrix (Fin 2) (Fin 2) ℤ := !![2,1;-1,-2]
theorem square : A*A=3 • (1:Matrix (Fin 2) (Fin 2) ℤ) := by ext i j;fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
theorem moments : Matrix.trace A=0 ∧ Matrix.trace (A*A)=6 ∧ Matrix.trace (A*A*A)=0 ∧ Matrix.trace (A*A*A*A)=18 := by norm_num [A,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]

#print axioms LeanMathProofs.Range1951_2000.N1995.transposition12
#print axioms LeanMathProofs.Range1951_2000.N1995.transposition23
#print axioms LeanMathProofs.Range1951_2000.N1995.transposition34
#print axioms LeanMathProofs.Range1951_2000.N1995.path_coeff
#print axioms LeanMathProofs.Range1951_2000.N1995.zero_degree_iff
#print axioms LeanMathProofs.Range1951_2000.N1995.square
#print axioms LeanMathProofs.Range1951_2000.N1995.moments
end LeanMathProofs.Range1951_2000.N1995
