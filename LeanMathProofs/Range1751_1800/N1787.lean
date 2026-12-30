import Mathlib
/-! Martinjak, JCMCC 131 (2026), 10.61091/jcmcc131-10, PDF pp4–5:
actual cyclic expansion of the printed T2 giving a 3-(12,22,11,6,2)
incidence design. No isomorphism or full automorphism order claim. -/
namespace LeanMathProofs.Range1751_1800.N1787

def blocks : List Nat := [63,455,3640,4032,1611,3219,2851,2701,1813,3173,2393,753,1449,3342,2646,1702,922,1394,2282,1244,2484,876]
def mem (b v : Nat) : Bool := b.testBit v
def count (vs : List Nat) : Nat := (blocks.filter fun b => vs.all (mem b)).length
def perm (v : Nat) : Nat := if v < 3 then v else 3 + 3 * ((v-3)/3) + ((v-3)%3+1)%3
def move (b : Nat) : Nat := ((List.range 12).filter (mem b)).foldl (fun m v => m + 2^(perm v)) 0
theorem blocks_valid : blocks.length = 22 ∧ blocks.Nodup ∧ blocks.all (fun b => ((List.range 12).filter (mem b)).length == 6) = true := by decide
theorem point_replication (i : Fin 12) : count [i.val] = 11 := by fin_cases i <;> decide
theorem triples_balanced (i j k : Fin 12) (h : i < j ∧ j < k) : count [i.val,j.val,k.val] = 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide
theorem order_three : (∀ i : Fin 12, perm (perm (perm i.val)) = i.val) ∧ perm 3 ≠ 3 := by decide
theorem incidence_automorphism : blocks.all (fun b => blocks.contains (move b)) = true := by decide

def blockOrbits : List (List Nat) := [[0],[1],[2],[3],[4,5,6],[7,8,9],[10,11,12],[13,14,15],[16,17,18],[19,20,21]]
def tactical := [0,1,2,3,6,9].map fun v => blockOrbits.map fun inds => (inds.filter fun i => mem (blocks[i]!) v).length
theorem printed_T2 : tactical = [[1,1,0,0,3,3,3,0,0,0],[1,1,0,0,3,0,0,3,3,0],[1,1,0,0,0,3,0,3,0,3],[1,0,1,0,1,1,2,1,2,2],[0,1,0,1,1,1,2,1,2,2],[0,0,1,1,2,2,1,2,1,1]] := by decide

#print axioms LeanMathProofs.Range1751_1800.N1787.blocks_valid
#print axioms LeanMathProofs.Range1751_1800.N1787.point_replication
#print axioms LeanMathProofs.Range1751_1800.N1787.triples_balanced
#print axioms LeanMathProofs.Range1751_1800.N1787.order_three
#print axioms LeanMathProofs.Range1751_1800.N1787.incidence_automorphism
#print axioms LeanMathProofs.Range1751_1800.N1787.printed_T2
end LeanMathProofs.Range1751_1800.N1787
