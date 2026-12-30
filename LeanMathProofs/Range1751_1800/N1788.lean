import Mathlib
/-! JCMCC131-20, Proposition 3.3 and Example 3.4 PDF p4:
Actual six-vertex digraph, arbors rooted 1,2,6 fixed; exactly six
root-1 spanning arbors contain the three fixed arcs. -/
namespace LeanMathProofs.Range1751_1800.N1788
def fixed : List (Nat × Nat) := [(5,4),(4,1),(3,2)]
def free : List (Nat × Nat) := [(1,2),(2,1),(3,4),(2,4),(2,5),(6,1),(6,5)]
def select (mask : Nat) : List (Nat × Nat) := fixed ++ (free.zipIdx.filter fun q => mask.testBit q.2).map Prod.fst
def outgoing (es : List (Nat × Nat)) (v : Nat) := es.filter (fun e => e.1 == v)
def next (es : List (Nat × Nat)) (v : Nat) := ((outgoing es v).headD (v,v)).2
def reaches (es : List (Nat × Nat)) (v : Nat) : Bool := ((List.range 5).foldl (fun x _ => next es x) v) == 1
def arbor (es : List (Nat × Nat)) : Bool :=
  (outgoing es 1).isEmpty && ([2,3,4,5,6].all fun v => (outgoing es v).length == 1 && reaches es v)
def good : List Nat := (List.range 128).filter fun s => arbor (select s)
theorem exact_six : good = [34,40,48,66,72,80] := by decide
theorem source_factor_pairs : good.map (fun s => (select s).filter fun e => e.1 == 2 || e.1 == 6) =
  [[(2,1),(6,1)],[(2,4),(6,1)],[(2,5),(6,1)],[(2,1),(6,5)],[(2,4),(6,5)],[(2,5),(6,5)]] := by decide
theorem nontrivial : arbor (select 34) = true ∧ arbor (select 0) = false := by decide
#print axioms LeanMathProofs.Range1751_1800.N1788.exact_six
#print axioms LeanMathProofs.Range1751_1800.N1788.source_factor_pairs
#print axioms LeanMathProofs.Range1751_1800.N1788.nontrivial
end LeanMathProofs.Range1751_1800.N1788
