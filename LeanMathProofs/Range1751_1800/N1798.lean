import Mathlib
/-! JCMCC130-01, fault-tolerant power domination definition (PDF p2)
and block graph theorem context: exact K1,3 finite propagation and
minimum counts for k=0,1,2. No general formula claim. -/
namespace LeanMathProofs.Range1751_1800.N1798
def vs (s : Nat) := (List.range 4).filter s.testBit
def adj (a b : Nat) : Bool := (a==0 && b != 0) || (b==0 && a != 0)
def initial (s : Nat) := (List.range 4).filter fun v => (vs s).contains v || (vs s).any (adj v)
def unmon (r : List Nat) (v : Nat) := (List.range 4).filter fun u => adj v u && !r.contains u
def force (r : List Nat) := (List.range 4).filter fun u => r.contains u || r.any (fun v => unmon r v == [u])
def pd (s : Nat) : Bool := ((List.range 4).foldl (fun r _ => force r) (initial s)).length == 4
def ft (s k : Nat) : Bool := (List.range 16).all fun f =>
  if (vs f).all (vs s).contains && (vs f).length ≤ k then pd (s ^^^ f) else true
def minFT (k : Nat) : Nat := ((List.range 16).filter fun s => ft s k).foldl (fun a s => min a (vs s).length) 4
theorem exact_minima : [minFT 0,minFT 1,minFT 2] = [1,3,4] := by decide
theorem witnesses : ft 1 0 = true ∧ ft 7 1 = true ∧ ft 15 2 = true ∧ ft 3 1 = false := by decide
theorem single_leaf_fails : pd 2=false ∧ pd 6=true := by decide
def printedStar (k : Nat) := if k%2=1 then 1+3*((k+1)/2)-1 else 1+3*(k/2)
theorem source_small_star_formula : [minFT 0,minFT 1,minFT 2] = [printedStar 0,printedStar 1,printedStar 2] := by decide
#print axioms LeanMathProofs.Range1751_1800.N1798.exact_minima
#print axioms LeanMathProofs.Range1751_1800.N1798.witnesses
#print axioms LeanMathProofs.Range1751_1800.N1798.single_leaf_fails
#print axioms LeanMathProofs.Range1751_1800.N1798.source_small_star_formula
end LeanMathProofs.Range1751_1800.N1798
