import Mathlib
/-! Banegas–Carlson–Froncek JCMCC129-07 Theorem4.1 PDF p8 Figure2.
Three printed σ+ labelings G1–G3, exact cyclic K15 decompositions
for k=1 independently verified. No general k claim. -/
namespace LeanMathProofs.Range1801_1850.N1804
abbrev E := List (Nat × Nat)
def graphs : List E := [[(1,2),(1,4),(0,2),(0,4),(0,6),(3,8),(5,12)],[(2,3),(2,4),(0,3),(0,4),(1,6),(1,7),(5,12)],[(2,3),(2,4),(0,3),(0,4),(6,11),(1,7),(5,12)]]
def shift (t : Nat) (es : E) : E := es.map fun e => let a := (e.1+t)%15; let b := (e.2+t)%15; (min a b,max a b)
def orbit (es : E) := (List.range 15).flatMap fun t => shift t es
def K15 : E := (List.range 15).flatMap fun a => ((List.range 15).filter fun b => a<b).map (a,·)
theorem source_lengths : graphs.all (fun es => (es.map fun e => e.2-e.1).toFinset == (List.range 7 |>.map (·+1)).toFinset)=true := by decide
set_option maxRecDepth 4096 in
theorem exact_decompositions : graphs.all (fun es => decide ((orbit es).Nodup ∧ (orbit es).toFinset=K15.toFinset))=true := by decide
theorem full_size : K15.length=105 ∧ (orbit graphs[0]!).length=105 := by decide
#print axioms LeanMathProofs.Range1801_1850.N1804.source_lengths
#print axioms LeanMathProofs.Range1801_1850.N1804.exact_decompositions
#print axioms LeanMathProofs.Range1801_1850.N1804.full_size
end LeanMathProofs.Range1801_1850.N1804
