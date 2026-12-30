import Mathlib
/-! Carlson–Hopkins–Sellers DML14 (2024), Thm3.1 p98–99 and Table3.1. Exact finite enumeration of half-conjugate partitions with only even overlined parts, n=8 and distinct-part counts. -/
namespace LeanMathProofs.Range1901_1950.N1924
def parts : ℕ → ℕ → ℕ → List (List ℕ)
 | _,0,_ => [[]]
 | 0,_+1,_ => []
 | f+1,n+1,m => ((List.range (min (n+1) m)).map (·+1)).flatMap (fun k => (parts f (n+1-k) k).map (k::·))
def conj (p : List ℕ) : List ℕ := (List.range (p.headD 0)).map (fun i => (p.filter (fun k => i<k)).length)
def evenDistinct (p : List ℕ) : Bool := decide p.Nodup && p.all (fun k => k%2==0)
def pairs (n : ℕ) : List (List ℕ × List ℕ) := (List.range (n+1)).flatMap (fun k => ((parts n k k).filter (fun p => conj p == p)).flatMap (fun p => ((parts n (n-k) (n-k)).filter evenDistinct).map (fun q => (p,q))))
def q (n : ℕ) : List (List ℕ) := (parts n n n).filter (fun p => decide p.Nodup)
theorem table8 : (pairs 8).length=6 ∧ (q 8).length=6 ∧ (pairs 8).Nodup ∧ (q 8).Nodup := by decide
theorem finite_counts : ((List.range 9).map (fun n => (pairs n).length)) = ((List.range 9).map (fun n => (q n).length)) := by decide
theorem source_pairs : ([],[8]) ∈ pairs 8 ∧ ([],[6,2]) ∈ pairs 8 ∧ ([2,2],[4]) ∈ pairs 8 := by decide
theorem complete_table : pairs 8 = [([],[6,2]),([],[8]),([2,2],[4]),([3,2,1],[2]),([3,3,2],[]),([4,2,1,1],[])] ∧ q 8=[[4,3,1],[5,2,1],[5,3],[6,2],[7,1],[8]] := by decide
#print axioms LeanMathProofs.Range1901_1950.N1924.table8
#print axioms LeanMathProofs.Range1901_1950.N1924.finite_counts
#print axioms LeanMathProofs.Range1901_1950.N1924.source_pairs
#print axioms LeanMathProofs.Range1901_1950.N1924.complete_table
end LeanMathProofs.Range1901_1950.N1924
