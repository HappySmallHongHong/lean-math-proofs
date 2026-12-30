import Mathlib
/-! Lee–Lesnevich–Precup, EJC33(4) (2026) P4.55, Examples8–9 p5. Exact limited scope: Actual recursive permutation lists and exact restricted inversion set with source h(i). Example8 counts n3–4:1,2, Example9 counts n3–4:2,2 and exact two n4 permutations. No all-n polynomial or log-concavity claim. -/
namespace LeanMathProofs.Range1951_2000.N1994

def insertAll (x:ℕ) (l:List ℕ) := (List.range (l.length+1)).map fun i=>l.take i++[x]++l.drop i
def perms : ℕ → List (List ℕ)
| 0=>[[]]
| n+1=>(perms n).flatMap (insertAll (n+1))
def invSet (h:ℕ→ℕ) (l:List ℕ) := ((List.range l.length).flatMap fun i=>((List.range l.length).filter (fun j => decide (i < j ∧ j+1 ≤ h (i+1) ∧ l[i]! > l[j]!))).map fun j=>(i+1,j+1))
def wanted (h:ℕ→ℕ) (n:ℕ) (S:List (ℕ×ℕ)) := (perms n).filter (fun l=>(invSet h l).toFinset==S.toFinset)
def h2 (i:ℕ) := i+2
def h9 (i:ℕ) := if i=2 then 4 else i+1
theorem source8 : (List.range 2).map (fun n=>(wanted h2 (n+3) [(1,2),(1,3),(2,3)]).length)=[1,2] := by decide
theorem source9 : (List.range 2).map (fun n=>(wanted h9 (n+3) [(2,3)]).length)=[2,2] := by decide
theorem source9_exact : (wanted h9 4 [(2,3)]).toFinset={[1,3,2,4],[2,3,1,4]} := by decide

#print axioms LeanMathProofs.Range1951_2000.N1994.source8
#print axioms LeanMathProofs.Range1951_2000.N1994.source9
#print axioms LeanMathProofs.Range1951_2000.N1994.source9_exact
end LeanMathProofs.Range1951_2000.N1994
