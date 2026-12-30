import Mathlib
/-! JCMCC128-06 Theorem1.4 PDF p2, source HOP(4,6)
instance: actual 5 couples, eight distinct meal non-partner matchings;
alternating cycle components size4 and6. No all-n theorem. -/
namespace LeanMathProofs.Range1751_1800.N1800
def rounds : List (List (Nat × Nat)) := [[(0,2),(1,3),(4,6),(5,8),(7,9)],[(0,3),(1,2),(4,7),(5,9),(6,8)],[(0,4),(1,5),(2,6),(3,9),(7,8)],[(0,9),(1,8),(2,4),(3,6),(5,7)],[(0,8),(1,9),(2,7),(3,4),(5,6)],[(0,5),(1,4),(2,8),(3,7),(6,9)],[(0,6),(1,7),(2,5),(3,8),(4,9)],[(0,7),(1,6),(2,9),(3,5),(4,8)]]
def allPairs := (List.range 10).flatMap fun a => ((List.range 10).filter fun b => a<b && a/2!=b/2).map (a,·)
def spouse : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9)]
def adj (es : List (Nat × Nat)) (a b : Nat) := es.contains (a,b) || es.contains (b,a)
def expand (es : List (Nat × Nat)) (r : List Nat) := (List.range 10).filter fun v => r.contains v || r.any (adj es v)
def size (r : List (Nat × Nat)) (v : Nat) := ((List.range 10).foldl (fun a _ => expand (r++spouse) a) [v]).length
def valid (r : List (Nat × Nat)) : Bool :=
    (List.range 10).all (fun v => ((r.filter fun e => e.1==v || e.2==v).length == 1)) &&
    (((List.range 10).filter fun v => size r v == 4).length == 4) &&
    (((List.range 10).filter fun v => size r v == 6).length == 6)
theorem factors : rounds.length=8 ∧ rounds.all valid=true := by decide
theorem all_nonpartner_edges : rounds.flatten.Nodup ∧ rounds.flatten.toFinset=allPairs.toFinset := by decide
#print axioms LeanMathProofs.Range1751_1800.N1800.factors
#print axioms LeanMathProofs.Range1751_1800.N1800.all_nonpartner_edges
end LeanMathProofs.Range1751_1800.N1800
