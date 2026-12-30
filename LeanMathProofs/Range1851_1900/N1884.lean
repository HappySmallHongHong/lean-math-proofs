import Mathlib

/- FagioloDirectedTriads — Fagiolo 2007 arXiv physics/0612169 Eqs4-7
Three-vertex loopless directed triangle adjacency, Fagiolo symmetrized cube numerator and corrected degree denominator; actual cyclic/transitive/mutual scores, algebraic actual triangle product.
https://arxiv.org/pdf/physics/0612169 -/
set_option autoImplicit false
namespace LeanMathProofs.Range1851_1900.N1884
def dTot (A : Fin 3 → Fin 3 → ℕ) (i : Fin 3) := ∑ j, (A i j+A j i)
def dRecip (A : Fin 3 → Fin 3 → ℕ) (i : Fin 3) := ∑ j, A i j*A j i
def sym (A : Fin 3 → Fin 3 → ℕ) (i j : Fin 3) := A i j+A j i
def num (A : Fin 3 → Fin 3 → ℕ) (i : Fin 3) : ℚ := (∑ j : Fin 3, ∑ k : Fin 3, (sym A i j*sym A j k*sym A k i:ℕ):ℕ)/2
def denom (A : Fin 3 → Fin 3 → ℕ) (i : Fin 3) : ℚ :=
 (dTot A i:ℚ)*(dTot A i-1)-2*dRecip A i
def cc (A : Fin 3 → Fin 3 → ℕ) (i : Fin 3) := num A i/denom A i
def cycle (i j : Fin 3) : ℕ := if (j.val+3-i.val)%3=1 then 1 else 0
def transit (i j : Fin 3) : ℕ := if i.val < j.val then 1 else 0
def reciprocal (i j : Fin 3) : ℕ := if i.val ≠ j.val then 1 else 0
theorem actual_triads : ∀ i : Fin 3, dTot cycle i=2 ∧ dRecip cycle i=0 ∧ cc cycle i=1/2 ∧
 dTot transit i=2 ∧ cc transit i=1/2 ∧ dTot reciprocal i=4 ∧ dRecip reciprocal i=2 ∧ cc reciprocal i=1 := by
 intro i; fin_cases i <;> simp only [dTot,dRecip,cc,num,denom,sym,Fin.sum_univ_three] <;> norm_num [cycle,transit,reciprocal]
def adj (a b c d e f : ℕ) : Fin 3 → Fin 3 → ℕ :=
 fun i j => if i.val=0 then (if j.val=1 then a else if j.val=2 then b else 0)
 else if i.val=1 then (if j.val=0 then c else if j.val=2 then d else 0)
 else if j.val=0 then e else if j.val=1 then f else 0
theorem actual_product (a b c d e f : ℕ) :
 num (adj a b c d e f) 0=(a+c:ℚ)*(d+f)*(b+e) := by
 simp only [num,sym,Fin.sum_univ_three]
 norm_num [adj]
 ring
#print axioms actual_triads
#print axioms actual_product
end LeanMathProofs.Range1851_1900.N1884
