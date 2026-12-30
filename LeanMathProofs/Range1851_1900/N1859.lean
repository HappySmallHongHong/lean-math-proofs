import Mathlib
/-! DML17 81–86 Theorem2.1 proof, p82. Q(n,m) degree multiplicities from source; exact total degree and square sums, conditional on those counts, no global planar extremum claim. -/
namespace LeanMathProofs.Range1851_1900.N1859
def degreeSum (n m : ℤ) :=
  2*(n-1)+(m-2*n+2)*4+2*3+(3*n-m-6)*2
def squares (n m : ℤ) :=
  2*(n-1)^2+(m-2*n+2)*4^2+2*3^2+(3*n-m-6)*2^2
theorem multiplicities (n m : ℤ) (_hn : 5 ≤ n) (hm : 2*n-2 ≤ m) (hm' : m ≤ 3*n-6) :
    (0 ≤ (m-2*n+2)) ∧ (0 ≤ (3*n-m-6)) ∧ (2+(m-2*n+2)+2+(3*n-m-6)=n) := by omega
theorem degree_count (n m : ℤ) : degreeSum n m=2*m := by unfold degreeSum;ring
theorem square_formula (n m : ℤ) :
    squares n m=2*n^2+12*m-24*n+28 := by unfold squares;ring
theorem deletion_identity (neighbors : List ℤ) :
    (neighbors.map fun x=>x^2-(x-1)^2).sum = 2*neighbors.sum-neighbors.length := by
  induction neighbors with
  | nil => simp
  | cons a l ih => simp [ih];ring
def Q10 (i j : Fin 10) : Bool :=
  if i=j then false else
  if i.val ≤ 1 then true else if j.val ≤ 1 then true else
  if (2 : ℕ) ≤ i.val then (if i.val ≤ 5 then j.val==i.val+1 else false) ||
    (if (2 : ℕ) ≤ j.val then if j.val ≤ 5 then i.val==j.val+1 else false else false) else false
def degree (i : Fin 10) := ((Finset.univ : Finset (Fin 10)).filter fun j=>Q10 i j).card
theorem source_degree_sequence :
    (List.finRange 10).map degree = [9,9,3,4,4,4,3,2,2,2] := by decide
theorem source_Q10_21 : degreeSum 10 21=42 ∧ squares 10 21=240 := by norm_num [degreeSum,squares]
#print axioms LeanMathProofs.Range1851_1900.N1859.multiplicities
#print axioms LeanMathProofs.Range1851_1900.N1859.degree_count
#print axioms LeanMathProofs.Range1851_1900.N1859.square_formula
#print axioms LeanMathProofs.Range1851_1900.N1859.deletion_identity
#print axioms LeanMathProofs.Range1851_1900.N1859.source_degree_sequence
#print axioms LeanMathProofs.Range1851_1900.N1859.source_Q10_21
end LeanMathProofs.Range1851_1900.N1859
