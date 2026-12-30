import Mathlib
/-! Tanaka JCMCC130-05 Theorem1.8 PDF p3: exact P3 strong K2
product, linear forest decomposition and maximum-degree lower bound. -/
namespace LeanMathProofs.Range1801_1850.N1803
def allE := (List.range 6).flatMap fun a => ((List.range 6).filter fun b => a<b && b/2≤a/2+1).map (a,·)
def pathEdges (p : List Nat) := (p.zip p.tail).map fun e => (min e.1 e.2,max e.1 e.2)
def forests : List (List (List Nat)) := [[[4,2,0,1,3,5]],[[1,2,3,0],[4,5]],[[2,5],[3,4]]]
def fEdges (f : List (List Nat)) := f.flatMap pathEdges
theorem three_linear_forests : forests.length=3 ∧ (forests.map List.flatten).all (fun vs => decide vs.Nodup)=true ∧
  (forests.flatMap fEdges).Nodup ∧ (forests.flatMap fEdges).toFinset=allE.toFinset := by decide
theorem max_degree : ((allE.filter fun e => e.1==2 || e.2==2).length)=5 := by decide
theorem two_impossible (d₁ d₂ : Nat) (h₁ : d₁≤2) (h₂ : d₂≤2) : d₁+d₂≠5 := by omega
#print axioms LeanMathProofs.Range1801_1850.N1803.three_linear_forests
#print axioms LeanMathProofs.Range1801_1850.N1803.max_degree
#print axioms LeanMathProofs.Range1801_1850.N1803.two_impossible
end LeanMathProofs.Range1801_1850.N1803
