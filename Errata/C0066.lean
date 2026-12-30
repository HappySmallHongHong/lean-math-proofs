import Mathlib
/-! Antony–Sangeetha JCMCC128-23 Theorem2.3 PDF p5 (printed p369).
P4 comb P4 rooted at first tooth vertex: printed value 12,
explicit paired dominating witness of cost 11. Lower optimum
not asserted here; contradiction to the printed value is sufficient. -/
namespace LeanMathProofs.Corrections.C0066
def es : List (Nat × Nat) := (List.range 4).flatMap (fun i => (List.range 3).map fun j => (4*i+j,4*i+j+1)) ++ [(0,4),(4,8),(8,12)]
def S : List Nat := [1,2,4,5,6,8,9,10,13,14]
def M : List (Nat × Nat) := [(1,2),(4,8),(5,6),(9,10),(13,14)]
def adj (a b : Nat) : Bool := es.contains (a,b) || es.contains (b,a)
def remaining := (List.range 16).filter fun v => !S.contains v
def residual := es.filter fun e => !S.contains e.1 && !S.contains e.2
theorem paired_dominating : S.Nodup ∧ S.length=10 ∧
    (List.range 16).all (fun v => S.contains v || S.any (adj v))=true ∧
    M.all (fun e => adj e.1 e.2)=true ∧ (M.flatMap fun e => [e.1,e.2]).Nodup ∧
    (M.flatMap fun e => [e.1,e.2]).toFinset=S.toFinset := by decide
theorem residual_independent : remaining=[0,3,7,11,12,15] ∧ residual=[] := by decide
theorem printed_counterexample : S.length + 1 = 11 ∧ S.length+1 < 4*(4+2)/2 := by decide
#print axioms LeanMathProofs.Corrections.C0066.paired_dominating
#print axioms LeanMathProofs.Corrections.C0066.residual_independent
#print axioms LeanMathProofs.Corrections.C0066.printed_counterexample
end LeanMathProofs.Corrections.C0066
