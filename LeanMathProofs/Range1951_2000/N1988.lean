import Mathlib
/-! Adin–Bagno–Roichman, EJC33(4) (2026) P4.14, Proposition13 p4 and Observation18 pp5–6. Exact limited scope: Executable permutations and rotations; exact maximum rotation inversion-sum n1..4, reverse permutation achieves source formula on n1..6. General algebraic cyclic-weighted-inversion invariance under the two exact displayed shift-difference hypotheses. No full arbitrary permutation shift-identity or graph sorting diameter theorem. -/
namespace LeanMathProofs.Range1951_2000.N1988

def insertAll (x:ℕ) (l:List ℕ) := (List.range (l.length+1)).map fun i=>l.take i++[x]++l.drop i
def perms : ℕ → List (List ℕ)
| 0=>[[]]
| n+1=>(perms n).flatMap (insertAll (n+1))
def inv (l:List ℕ) := ((List.range l.length).map fun i => ((List.range l.length).filter (fun j=>i<j ∧ l[i]!>l[j]!)).length).sum
def rotations (l:List ℕ) := (List.range l.length).map fun i=>l.drop i++l.take i
def total (l:List ℕ) := ((rotations l).map inv).sum
def maxTotal (n:ℕ) := ((perms n).map total).foldl max 0
theorem finite_max : (List.range 4).map (fun n=>maxTotal (n+1))=[0,1,5,14] := by decide
theorem shift_invariant (n m v w v' w':ℤ)
 (h1:v'-v=n+1-2*m) (h2:2*(w'-w)=(n-m)*(n-m+1)-m*(m-1)) :
 n*v'-2*w'=n*v-2*w := by linear_combination n*h1-h2
theorem reverse_achieves : (List.range 6).all (fun n=>6*total (List.range (n+1)).reverse=(n+1)*(2*n+1)*n)=true := by decide

#print axioms LeanMathProofs.Range1951_2000.N1988.finite_max
#print axioms LeanMathProofs.Range1951_2000.N1988.shift_invariant
#print axioms LeanMathProofs.Range1951_2000.N1988.reverse_achieves
end LeanMathProofs.Range1951_2000.N1988
