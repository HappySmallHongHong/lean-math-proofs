import Mathlib
/-! JCMCC128-21 Theorem 2.1 PDF p6: one-edge subdivision
connected domination. Exact four-vertex finite cases for distinguished
edge 01, plus equality and strict examples. -/
namespace LeanMathProofs.Range1751_1800.N1796
def E := List (Nat × Nat)
def adj (es : E) (a b : Nat) : Bool := es.contains (a,b) || es.contains (b,a)
def vertices (n s : Nat) := (List.range n).filter s.testBit
def expand (es : E) (vs reach : List Nat) := vs.filter fun v => reach.contains v || reach.any (adj es v)
def reached (es : E) (vs : List Nat) (v : Nat) := (List.range vs.length).foldl (fun r _ => expand es vs r) [v]
def connected (es : E) (vs : List Nat) : Bool := !vs.isEmpty && (reached es vs vs.head!).length == vs.length
def dominating (n : Nat) (es : E) (vs : List Nat) : Bool := (List.range n).all fun v => vs.contains v || vs.any (adj es v)
def cds (n : Nat) (es : E) (s : Nat) := connected es (vertices n s) && dominating n es (vertices n s)
def gamma (n : Nat) (es : E) : Nat := ((List.range (2^n)).filter (cds n es)).foldl (fun a s => min a (vertices n s).length) n
def baseEdges : E := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def graph (m : Nat) : E := ((baseEdges.zipIdx).filter fun x => m.testBit x.2).map Prod.fst
def sub (n : Nat) (es : E) : E := es.filter (· != (0,1)) ++ [(0,n),(1,n)]
def check (m : Nat) : Bool := if m.testBit 0 && connected (graph m) (List.range 4) then
  let a := gamma 4 (graph m); let b := gamma 5 (sub 4 (graph m)); decide (a≤b ∧ b≤a+1) else true
theorem finite_cases (q : Fin 8) : ((List.range 8).map (fun i => q.val*8+i)).all check = true := by
  fin_cases q <;> decide
theorem equality_witness : gamma 5 [(0,1),(0,2),(0,4),(1,2),(2,3)] = 2 ∧
    gamma 6 (sub 5 [(0,1),(0,2),(0,4),(1,2),(2,3)]) = 2 := by decide
theorem strict_witness : gamma 4 baseEdges=1 ∧ gamma 5 (sub 4 baseEdges)=2 := by decide
#print axioms LeanMathProofs.Range1751_1800.N1796.finite_cases
#print axioms LeanMathProofs.Range1751_1800.N1796.equality_witness
#print axioms LeanMathProofs.Range1751_1800.N1796.strict_witness
end LeanMathProofs.Range1751_1800.N1796
