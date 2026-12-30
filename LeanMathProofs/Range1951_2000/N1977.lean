import Mathlib
/-! Mark Shattuck, INTEGERS26 (2026) A71, Table1 p2 and §2.3.1 pp8–9. Exact limited scope: Actual recursive Catalan words (first letter1, positive next letter≤previous+1); maximal strictly decreasing runs include singletons. Exact words length4 count14 and aggregate descent-run formula C(2n,n)−C(2n−2,n−1) for n=1..5. No all-size theorem. -/
namespace LeanMathProofs.Range1951_2000.N1977

def words : ℕ → List (List ℕ)
| 0 => [[]]
| n+1 => (words n).flatMap fun l =>
  (List.range (l.getLastD 0+1)).map fun k => l++[k+1]
def descRuns : List ℕ → ℕ
| a::b::xs => (if a≤b then 1 else 0)+descRuns (b::xs)
| [_] => 1
| [] => 0
def total (n : ℕ) := ((words n).map descRuns).sum
theorem words_four : (words 4).length=14 := by decide
theorem runs_formula : (List.range 5).all (fun k =>
 let n:=k+1
 total n=Nat.choose (2*n) n - Nat.choose (2*n-2) (n-1))=true := by decide

#print axioms LeanMathProofs.Range1951_2000.N1977.words_four
#print axioms LeanMathProofs.Range1951_2000.N1977.runs_formula
end LeanMathProofs.Range1951_2000.N1977
