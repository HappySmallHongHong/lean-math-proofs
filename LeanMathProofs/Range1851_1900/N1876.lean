import Mathlib

/- KarmarkarKarpNonOptimal — Mertens 2003 number partitioning p2 differencing algorithm & explicit {8,7,6,5,4}
Finite largest-differencing number partition heuristic on actual {8,7,6,5,4}; complete step trace and actual zero-discrepancy feasible partition.
https://arxiv.org/pdf/cond-mat/0310317 -/
set_option autoImplicit false
namespace LeanMathProofs.Range1851_1900.N1876
def insertDesc (a : ℕ) : List ℕ → List ℕ
 | [] => [a]
 | b::bs => if a ≥ b then a::b::bs else b::insertDesc a bs
def sortDesc : List ℕ → List ℕ
 | [] => []
 | a::as => insertDesc a (sortDesc as)
def step (xs : List ℕ) : List ℕ :=
 match sortDesc xs with
 | a::b::rest => (a-b)::rest
 | ys => ys
def run : ℕ → List ℕ → List ℕ
 | 0,xs => xs
 | n+1,xs => run n (step xs)
theorem actual_steps : step [8,7,6,5,4]=[1,6,5,4] ∧ step [1,6,5,4]=[1,4,1] ∧
 step [1,4,1]=[3,1] ∧ step [3,1]=[2] ∧ run 4 [8,7,6,5,4]=[2] := by decide
def gap (A B : List ℕ) : ℕ := A.sum-B.sum+(B.sum-A.sum)
theorem perfect_partition : ([8,7]++[6,5,4]).Perm [8,7,6,5,4] ∧ gap [8,7] [6,5,4]=0 := by decide
theorem nonoptimal : ∃ A B : List ℕ, (A++B).Perm [8,7,6,5,4] ∧ gap A B < (run 4 [8,7,6,5,4]).headD 0 := by
 exact ⟨[8,7],[6,5,4],by decide,by decide⟩
theorem scaled_witness (k : ℕ) (hk : 0 < k) : gap [8*k,7*k] [6*k,5*k,4*k]=0 ∧ 0 < 2*k := by
 simp [gap]; omega
#print axioms actual_steps
#print axioms perfect_partition
#print axioms nonoptimal
#print axioms scaled_witness
end LeanMathProofs.Range1851_1900.N1876
