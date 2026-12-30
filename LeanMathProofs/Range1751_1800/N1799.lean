import Mathlib
/-! JCMCC128-08 Theorem2.1 PDF p3: smallest-last deletion then
greedy reverse coloring on triangular prism. Actual finite choices;
both uniform tie-breaking probability and order-count distinction. -/
namespace LeanMathProofs.Range1751_1800.N1799
def adj (a b : Nat) : Bool := a != b && (a/3 == b/3 || a%3 == b%3)
def deg (s : List Nat) (v : Nat) := (s.filter (adj v)).length
def ties (s : List Nat) := s.filter fun v => s.all fun w => deg s v ≤ deg s w
def orders (fuel : Nat) (s : List Nat) : List (List Nat × Nat) :=
  match fuel with
  | 0 => if s.isEmpty then [([],1)] else []
  | k+1 => if s.isEmpty then [([],1)] else
    let t := ties s
    t.flatMap fun v => (orders k (s.erase v)).map fun p => (v::p.1,p.2 * t.length)
def put (cs : List (Nat × Nat)) (v : Nat) :=
  let used := (cs.filter fun x => adj v x.1).map Prod.snd
  let c := ((List.range 6).filter fun k => !used.contains k).headD 6
  (v,c)::cs
def colors (p : List Nat) : Nat := (p.reverse.foldl put [] |>.map Prod.snd).foldl max 0 + 1
def branch (v : Nat) := (orders 5 ((List.range 6).erase v)).map fun p => (v::p.1,p.2*6)
theorem branch_counts (v : Fin 6) :
    (branch v).length = 28 ∧ ((branch v).filter fun p => colors p.1 == 3).length = 8 ∧
    ((branch v).filter fun p => colors p.1 == 4).length = 20 := by
  fin_cases v <;> decide
theorem branch_probability (v : Fin 6) :
    ((branch v).all (fun p => decide (p.2 ∣ 864))=true) ∧
    (((branch v).filter fun p => colors p.1 == 3).map (fun p => 864/p.2)).sum = 64 ∧
    (((branch v).filter fun p => colors p.1 == 4).map (fun p => 864/p.2)).sum = 80 := by
  fin_cases v <;> decide
theorem total_probability : (6:ℚ)*(64/864)=4/9 ∧ (6:ℚ)*(80/864)=5/9 := by norm_num
#print axioms LeanMathProofs.Range1751_1800.N1799.branch_counts
#print axioms LeanMathProofs.Range1751_1800.N1799.branch_probability
#print axioms LeanMathProofs.Range1751_1800.N1799.total_probability
end LeanMathProofs.Range1751_1800.N1799
