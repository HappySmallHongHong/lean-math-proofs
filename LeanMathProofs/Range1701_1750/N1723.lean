import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Nov 2025, Guts Round Q11.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/problems.pdf#page=2
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/guts/solutions.pdf#page=6
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1723

def flipWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (flipWords n).flatMap fun l => [false::l,true::l]
def flip (axis : Bool) (p : Bool × Bool) : Bool × Bool :=
  if axis then (!p.1,p.2) else (p.1,!p.2)
def preserves (l : List Bool) : Bool :=
  let corners := [(false,false),(false,true),(true,false),(true,true)]
  corners.all fun p => l.foldl (fun p x=>flip x p) p == p
theorem total : (flipWords 8).length=256 := by decide
theorem count : ((flipWords 8).filter preserves).length=128 := by decide
#print axioms total
#print axioms count

end LeanMathProofs.Range1701_1750.N1723
