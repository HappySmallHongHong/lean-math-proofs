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
/-! Official HMMT 2026-feb-gutsQ15.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=4
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=10
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1841
open BigOperators

def s6 (m:ℕ) : ℕ := (if m.testBit 0 then 6 else 0)+(if m.testBit 1 then 36 else 0)+(if m.testBit 2 then 216 else 0)+(if m.testBit 3 then 1296 else 0)
def s2 (m:ℕ) : ℕ := (List.range 11).foldl (fun a i=>a+if m.testBit i then 2^i else 0) 0
theorem bit_value (m i:ℕ) : (if m.testBit i then 2^i else 0)=m/2^i%2*2^i := by
  rw [Nat.testBit_to_div_mod]
  simp only [decide_eq_true_eq]
  split_ifs with h
  · rw [h,one_mul]
  · have hzero:m/2^i%2=0:=by omega
    rw [hzero,zero_mul]
theorem binary : ∀ m:Fin 2048,s2 m.val=m.val := by
  intro m
  simp only [s2,bit_value]
  change (0 + (m.val/2^0%2)*2^0 + (m.val/2^1%2)*2^1 + (m.val/2^2%2)*2^2 + (m.val/2^3%2)*2^3 + (m.val/2^4%2)*2^4 + (m.val/2^5%2)*2^5 + (m.val/2^6%2)*2^6 + (m.val/2^7%2)*2^7 + (m.val/2^8%2)*2^8 + (m.val/2^9%2)*2^9 + (m.val/2^10%2)*2^10) = m.val
  norm_num
  have hm:=m.isLt
  omega
theorem complement (m:Fin 16) : ∃! b:Fin 2048,s2 b.val+s6 m.val=2026 := by
  have hm : ∀ m:Fin 16,s6 m.val≤2026 := by decide
  refine ⟨⟨2026-s6 m.val,by have :=hm m; omega⟩,?_,?_⟩
  · change s2 (2026-s6 m.val)+s6 m.val=2026
    have he:=binary (⟨2026-s6 m.val,by omega⟩:Fin 2048)
    change s2 (2026-s6 m.val)=2026-s6 m.val at he
    rw [he]; have :=hm m; omega
  · intro b hb
    change s2 b.val+s6 m.val=2026 at hb
    rw [binary] at hb
    apply Fin.ext
    change b.val=2026-s6 m.val
    omega
def solutions : List (ℕ×ℕ) := (List.range 16).map fun m=>(2026-s6 m,m)
theorem count : solutions.length=16 := by decide
#print axioms bit_value
#print axioms binary
#print axioms complement
#print axioms count

end LeanMathProofs.Range1801_1850.N1841
