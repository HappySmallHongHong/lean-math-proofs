import Mathlib
/-! Azhar–Nadeem–Shang JCMCC128-10 Theorem2.2 PDF pp3–4:
actual T3 polytope graph, partition dimension bounds 3≤pd≤4.
Explicit source four-cell partition and exhaustive two-cell exclusion. -/
namespace LeanMathProofs.Range1801_1850.N1802
def es : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,4),(2,5),(3,6),(4,7),(5,8),(6,7),(6,8),(7,8)]
def adj (a b : Nat) := es.contains (a,b) || es.contains (b,a)
def expand (r : List Nat) := (List.range 9).filter fun v => r.contains v || r.any (adj v)
def reach (a k : Nat) := (List.range k).foldl (fun r _ => expand r) [a]
def dist (a b : Nat) := ((List.range 9).filter fun k => (reach a k).contains b).headD 9
def D : List (List Nat) := [[0,1,1,1,2,1,2,3,2],[1,0,1,1,1,2,2,2,3],[1,1,0,2,1,1,3,2,2],[1,1,2,0,2,2,1,2,2],[2,1,1,2,0,2,2,1,2],[1,2,1,2,2,0,2,2,1],[2,2,3,1,2,2,0,1,1],[3,2,2,2,1,2,1,0,1],[2,3,2,2,2,1,1,1,0]]
def dc (v : Nat) (cell : List Nat) : Nat := (cell.map fun u => (D[v]!)[u]!).foldl min 9
def profiles (cells : List (List Nat)) : List (List Nat) := (List.range 9).map fun v => cells.map (dc v)
def binary (m : Nat) : List (List Nat) := [(List.range 9).filter m.testBit,(List.range 9).filter fun v => !m.testBit v]
theorem actual_distances (v : Fin 9) : (List.range 9).map (dist v.val)=D[v.val]! := by fin_cases v <;> decide
theorem no_two (q : Fin 32) :
  ((List.range 16).map fun i => q.val*16+i).all (fun m => !decide ((profiles (binary m)).Nodup))=true := by
  fin_cases q <;> decide
theorem four_witness : (profiles [[0,1,2,3,4,5],[6],[7],[8]]).Nodup := by decide
#print axioms LeanMathProofs.Range1801_1850.N1802.actual_distances
#print axioms LeanMathProofs.Range1801_1850.N1802.no_two
#print axioms LeanMathProofs.Range1801_1850.N1802.four_witness
end LeanMathProofs.Range1801_1850.N1802
