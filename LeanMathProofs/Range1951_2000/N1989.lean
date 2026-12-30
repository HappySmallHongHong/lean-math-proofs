import Mathlib
/-! Philippe Nadeau, EJC33(4) (2026) P4.15, Theorem1 and Pclosest p2. Exact limited scope: Executable nearest-left/right bilateral parking with source tie-right rule on occupied spots and unbounded integer street. Exact finite n1..3 counts 1,3,16 matching (n+1)^(n−1), local nearest and translated examples. No general local-procedure universality theorem. -/
namespace LeanMathProofs.Range1951_2000.N1989

def nearestRight (occ:List ℤ) (a:ℤ) : ℤ :=
 (List.range (occ.length+1)).foldl (fun r i=>if r∈occ then a+(i:ℤ)+1 else r) a
def nearestLeft (occ:List ℤ) (a:ℤ) : ℤ :=
 (List.range (occ.length+1)).foldl (fun r i=>if r∈occ then a-(i:ℤ)-1 else r) a
def place (occ:List ℤ) (a:ℤ) : ℤ :=
 let r:=nearestRight occ a
 let l:=nearestLeft occ a
 if a-l<r-a then l else r
def parking (l:List ℤ) : List ℤ := l.foldl (fun occ a=>occ++[place occ a]) []
def words (n:ℕ) : ℕ→List (List ℤ)
| 0=>[[]]
| k+1=>(words n k).flatMap fun l=>(List.range n).map fun i=>l++[(i:ℤ)+1]
def count (n:ℕ) := ((words n n).filter (fun l=>(parking l).toFinset==((List.range n).map (fun i=>(i:ℤ)+1)).toFinset)).length
theorem nearest_sample : place [1,2] 2=3 ∧ place [2,3] 2=1 ∧ place [2] 2=3 := by decide
theorem counts : (List.range 3).map (fun i=>count (i+1))=[1,3,16] := by decide
theorem translated_place : place [5,6] 6=place [1,2] 2+4 ∧ place [6,7] 6=place [2,3] 2+4 := by decide

#print axioms LeanMathProofs.Range1951_2000.N1989.nearest_sample
#print axioms LeanMathProofs.Range1951_2000.N1989.counts
#print axioms LeanMathProofs.Range1951_2000.N1989.translated_place
end LeanMathProofs.Range1951_2000.N1989
