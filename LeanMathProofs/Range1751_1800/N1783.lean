import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q24.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=5
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=13
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1783
open BigOperators

noncomputable def f (x:ℝ):ℝ := x^2+6*x+6
noncomputable def it : ℕ→ℝ→ℝ | 0,x=>x | k+1,x=>f (it k x)
theorem closed (k:ℕ) (x:ℝ) : it k x=(x+3)^(2^k)-3 := by
  induction k with
  | zero => simp [it]
  | succ k ih => rw [it,ih,pow_succ,pow_mul]; unfold f; ring
noncomputable def root : ℝ := (3:ℝ)^((1:ℝ)/64)-3
theorem root_power : (root+3)^64=3 := by
  unfold root; rw [sub_add_cancel,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]; norm_num
theorem maximum : it 6 root=0 ∧ ∀ x:ℝ,it 6 x=0→x≤root := by
  refine ⟨?_,?_⟩
  · rw [closed]; norm_num; rw [root_power]; norm_num
  · intro x hx; rw [closed] at hx; norm_num at hx
    by_contra! h
    have hp : 0<root+3 := by unfold root; rw [sub_add_cancel]; exact Real.rpow_pos_of_pos (by norm_num) _
    have hlt : root+3<x+3 := by linarith
    have hh : (root+3)^64<(x+3)^64 := pow_lt_pow_left₀ hlt hp.le (by decide)
    rw [root_power] at hh; linarith
#print axioms closed
#print axioms root_power
#print axioms maximum

end LeanMathProofs.Range1751_1800.N1783
