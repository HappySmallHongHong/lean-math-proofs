import Mathlib
/-! DML17 15–21 Eq1 and Lemma2.1. Non-self-centrality from sorted eccentricity multiplicities, exact pairwise deviation formula for three levels and source D(n,p) class small nontrivial instances; conditional multiset only. -/
namespace LeanMathProofs.Range1851_1900.N1861
def nsc (es : List ℤ) := ((es.zipIdx).flatMap fun z => (es.drop (z.2+1)).map fun e=>|z.1-e|).sum
theorem triple (a b c : ℤ) (h1 : c≤b) (h2 : b≤a) :
    nsc [a,b,c] = 2*(a-c) := by
  simp [nsc,abs_of_nonneg (by omega : 0≤a-b),abs_of_nonneg (by omega : 0≤a-c),abs_of_nonneg (by omega : 0≤b-c)]
  ring
def weighted (a b c : ℤ) (l m n : ℤ) := l*m*(a-b)+l*n*(a-c)+m*n*(b-c)
theorem transfer (a b c l m n : ℤ) :
    weighted a b c l m n = l*(m+n)*(a-b)+n*(l+m)*(b-c) := by unfold weighted;ring
set_option maxRecDepth 2048 in
theorem source_D18_10 : nsc ([9,9,9,9,9,9,8,8,7,7,6,6,6,6,6,6,5,5])=264 := by decide
theorem witness : nsc [4,4,4,3,3,2] = weighted 4 3 2 3 2 1 := by decide
#print axioms LeanMathProofs.Range1851_1900.N1861.triple
#print axioms LeanMathProofs.Range1851_1900.N1861.transfer
#print axioms LeanMathProofs.Range1851_1900.N1861.source_D18_10
#print axioms LeanMathProofs.Range1851_1900.N1861.witness
end LeanMathProofs.Range1851_1900.N1861
