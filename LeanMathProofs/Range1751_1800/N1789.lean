import Mathlib
/-! JCMCC128-01, Theorem 2.3 PDF p4: exact edge-disjoint
triangle packing enumeration on Kn, n≤5, including source recurrence
partition by last-vertex degree. No asymptotic claim. -/
namespace LeanMathProofs.Range1751_1800.N1789
def edges (n : Nat) := (List.range n).flatMap fun i => ((List.range n).filter fun j => i < j).map (i,·)
def triangles (n : Nat) := (List.range n).flatMap fun i => ((List.range n).filter fun j => i < j).flatMap fun j => ((List.range n).filter fun k => j < k).map fun k => [(i,j),(i,k),(j,k)]
def choose (n mask : Nat) := ((triangles n).zipIdx.filter fun x => mask.testBit x.2).map Prod.fst
def packing (ts : List (List (Nat × Nat))) : Bool := ts.flatten.Nodup
def bound (n : Nat) := 2^(triangles n).length
def block (n q : Nat) := ((List.range 32).map (fun i => 32*q+i)).filter fun m => m < bound n && packing (choose n m)
def masks (n : Nat) := (List.range ((bound n + 31)/32)).flatMap (block n)
def incident (n m : Nat) : Nat := ((choose n m).filter fun t => t.any fun e => e.1 == n-1 || e.2 == n-1).length
def byLast (n j : Nat) := ((masks n).filter fun m => incident n m == j).length
theorem small_counts : (List.range 6).map (fun n => (masks n).length) = [1,1,1,2,5,26] := by decide
theorem last_vertex_partition : [byLast 5 0,byLast 5 1,byLast 5 2] = [5,18,3] := by decide
theorem recurrence_instance : (masks 5).length = (masks 4).length + 6*3 + 3*1 := by decide
def avoid (n : Nat) (es : List (Nat × Nat)) := ((masks n).filter fun m => es.all fun e => !((choose n m).flatten.contains e)).length
theorem actual_avoiding_counts : avoid 4 [(0,1)]=3 ∧ avoid 4 [(0,1),(2,3)]=1 := by decide
#print axioms LeanMathProofs.Range1751_1800.N1789.small_counts
#print axioms LeanMathProofs.Range1751_1800.N1789.last_vertex_partition
#print axioms LeanMathProofs.Range1751_1800.N1789.recurrence_instance
#print axioms LeanMathProofs.Range1751_1800.N1789.actual_avoiding_counts
end LeanMathProofs.Range1751_1800.N1789
