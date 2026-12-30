import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-feb-gutsQ20.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=4
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=13
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1843
open BigOperators

def rest (a:ℕ) : List ℕ := ([1,2,3,4,5,6]:List ℕ).erase a
def group (a:ℕ) : List (List ℕ) := (List.permutations' (rest a)).map (List.cons a)
def swapStep (l:List ℕ) (k:ℕ) : List ℕ := let i:=l.idxOf k; if i=0 then l else let prev:=l[i-1]!; (l.set (i-1) k).set i prev
def finish (per:List ℕ) : List ℕ := ([1,2,3,4,5,6]:List ℕ).foldl swapStep (0::per)
def good (per:List ℕ) : Bool := (finish per).head?=some 0
def subtotal (a:ℕ) : ℕ := ((group a).filter good).length
theorem group_spec (a:ℕ) (l:List ℕ) (ha:a∈([1,2,3,4,5,6]:List ℕ)) : a::l∈group a ↔ (a::l).Perm [1,2,3,4,5,6] := by
  have hbase:([1,2,3,4,5,6]:List ℕ).Perm (a::rest a):=List.perm_cons_erase ha
  have eq : a::l∈group a ↔ l.Perm (rest a) := by
    simp [group,List.mem_permutations']
  rw [eq]
  constructor
  · intro h; exact (h.cons a).trans hbase.symm
  · intro h; exact (h.trans hbase).cons_inv
theorem count1 : subtotal 1=0 := by decide
theorem count2 : subtotal 2=24 := by decide
theorem count3 : subtotal 3=42 := by decide
theorem count4 : subtotal 4=56 := by decide
theorem count5 : subtotal 5=67 := by decide
theorem count6 : subtotal 6=76 := by decide
theorem count : subtotal 1+subtotal 2+subtotal 3+subtotal 4+subtotal 5+subtotal 6=265 := by rw [count1,count2,count3,count4,count5,count6]
theorem lengths : ∀ a:Fin 6,(group (a.val+1)).length=120 := by decide
theorem probability : (265:ℚ)/720=53/144 := by norm_num
#print axioms group_spec
#print axioms count1
#print axioms count2
#print axioms count3
#print axioms count4
#print axioms count5
#print axioms count6
#print axioms lengths
#print axioms count
#print axioms probability

end LeanMathProofs.Range1801_1850.N1843
