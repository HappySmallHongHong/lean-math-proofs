import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-nov-gutsQ21. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=4
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=14 -/
namespace LeanMathProofs.Range1901_1950.N1908
open BigOperators

def bb (a b:Bool):ℤ := if !a && !b then 1 else 0
def abb (a b c:Bool):ℤ := if a && !b && !c then 1 else 0
def bba (a b c:Bool):ℤ := if !a && !b && c then 1 else 0
theorem local_diff (a b c:Bool) : abb a b c-bba a b c=bb b c-bb a b := by cases a <;> cases b <;> cases c <;> decide
def diff : List Bool→ℤ
| a::b::c::xs=>abb a b c-bba a b c+diff (b::c::xs)
| _=>0
def lastBB : List Bool→ℤ
| [a,b]=>bb a b
| _::b::c::xs=>lastBB (b::c::xs)
| _=>0
theorem telescope (a b:Bool) (xs:List Bool) : diff (a::b::xs)=lastBB (a::b::xs)-bb a b := by
  induction xs generalizing a b with
  | nil => simp [diff,lastBB]
  | cons c xs ih =>
    simp only [diff,lastBB,local_diff,ih]
    ring
def strings : ℕ → List (List Bool)
| 0=>[[]]
| n+1=>(strings n).map (true::·)++(strings n).map (false::·)
theorem complete (n:ℕ) (l:List Bool) : l∈strings n ↔ l.length=n := by
  induction n generalizing l with
  | zero => simp [strings]
  | succ n ih => cases l with
    | nil => simp [strings]
    | cons b l => cases b <;> simp [strings,ih]
theorem nodup (n:ℕ) : (strings n).Nodup := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings,List.nodup_append]
    refine ⟨ih.map (by intro a b h; simpa using h),ih.map (by intro a b h; simpa using h),?_⟩
    simp [List.disjoint_left]
def countBlock (a b:Bool):ℕ := ((strings 8).filter fun xs=>decide (diff (a::b::xs)=0)).length
theorem cTT : countBlock true true=192 := by decide
theorem cTF : countBlock true false=192 := by decide
theorem cFT : countBlock false true=192 := by decide
theorem cFF : countBlock false false=64 := by decide
theorem answer : countBlock true true+countBlock true false+countBlock false true+countBlock false false=640 := by rw [cTT,cTF,cFT,cFF]

#print axioms local_diff
#print axioms telescope
#print axioms complete
#print axioms nodup
#print axioms cTT
#print axioms cTF
#print axioms cFT
#print axioms cFF
#print axioms answer
end LeanMathProofs.Range1901_1950.N1908
