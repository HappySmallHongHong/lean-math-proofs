import Mathlib
/-! Frédéric Chapoton, EJC33(4) (2026) P4.21, Eq3 pp2–3 and Example5 p6. Exact limited scope: Actual weak chains of length n−1 in three-element total order with height rank0,1,2, weights 2^sum. Exact q=2, n2..5 cleared Example5 evaluation, general q-int successor specialized q=2. No general polynomial interpolation theorem. -/
namespace LeanMathProofs.Range1951_2000.N1990

def qint (q n:ℕ) := ((List.range n).map (fun i=>q^i)).sum
def weight (q:ℕ) (l:List ℕ) := if l.Pairwise (·≤·) then q^l.sum else 0
def words (d:ℕ) : ℕ→List (List ℕ)
| 0=>[[]]
| n+1=>(words d n).flatMap fun l=>(List.range d).map (l++[·])
def chainSum (d q n:ℕ) := ((words d (n-1)).map (weight q)).sum
theorem three_chain : (List.range 4).all (fun k=>
 let n:=k+2
 (1+2)*chainSum 3 2 n=qint 2 n*(1+2*qint 2 n))=true := by decide
theorem two_chain (n:ℕ) : qint 2 (n+1)=qint 2 n+2^n := by
 unfold qint;rw [List.range_succ,List.map_append,List.sum_append];simp

#print axioms LeanMathProofs.Range1951_2000.N1990.three_chain
#print axioms LeanMathProofs.Range1951_2000.N1990.two_chain
end LeanMathProofs.Range1951_2000.N1990
