import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Feb 2025 Guts Q28.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/problems.pdf#page=4
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/solutions.pdf#page=14
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1775
open BigOperators

def v : ℕ→ℕ→ℕ | 0,_=>0 | k+1,m=>v k (m/2)+((m+1)/2)^2
theorem v_eq (f : ℕ→ℕ) (h0:f 0=0) (hr:∀ m,f m=f (m/2)+((m+1)/2)^2) (k m:ℕ) (h:m<2^k) : f m=v k m := by
  induction k generalizing m with
  | zero =>
    have hm:m=0:=by omega
    subst m
    simp [h0,v]
  | succ k ih => rw [hr,v,ih (m/2)]; rw [pow_succ] at h; omega
theorem sumvalue : (∑ i ∈ Finset.range 31, (v 5 (i+1):ℚ)/((i+1)*(i+2)))=341/32 := by
  norm_num [Finset.sum_range_succ,v]
theorem answer (f : ℕ→ℕ) (h0:f 0=0) (hr:∀ m,f m=f (m/2)+((m+1)/2)^2) :
    (∑ i ∈ Finset.range 31, (f (i+1):ℚ)/((i+1)*(i+2)))=341/32 := by
  rw [←sumvalue]; apply Finset.sum_congr rfl; intro i hi
  have hi':i+1<2^5:=by have := Finset.mem_range.mp hi; omega
  rw [v_eq f h0 hr 5 (i+1) hi']
#print axioms v_eq
#print axioms sumvalue
#print axioms answer

end LeanMathProofs.Range1751_1800.N1775
