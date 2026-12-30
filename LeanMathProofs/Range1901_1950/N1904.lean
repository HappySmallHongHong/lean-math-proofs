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
/-! Official HMMT 2026-nov-gutsQ12. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=2
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=7 -/
namespace LeanMathProofs.Range1901_1950.N1904
open BigOperators

theorem ratio_iff (n k:ℕ) (hk:k≤n) : n.choose k∣n.choose (k+1) ↔ k+1∣n-k := by
  have hp:0<n.choose k:=Nat.choose_pos hk
  have eq:=Nat.choose_succ_right_eq n k
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r,?_⟩
    rw [hr] at eq
    have hh : n.choose k*(r*(k+1))=n.choose k*(n-k):=by simpa [mul_assoc] using eq
    have he:=Nat.eq_of_mul_eq_mul_left hp hh
    exact he.symm.trans (Nat.mul_comm r (k+1))
  · rintro ⟨r,hr⟩
    refine ⟨r,?_⟩
    rw [hr] at eq
    have hh : (k+1)*n.choose (k+1)=(k+1)*(n.choose k*r):=by simpa [mul_comm,mul_left_comm,mul_assoc] using eq
    exact Nat.eq_of_mul_eq_mul_left (by omega) hh
theorem minimal (n:ℕ) (hn:5≤n) (h:∀ k:Fin 5,n.choose k.val∣n.choose (k.val+1)) : 59≤n := by
  have h2:2∣n-1:=(ratio_iff n 1 (by omega)).mp (h 1)
  have h3:3∣n-2:=(ratio_iff n 2 (by omega)).mp (h 2)
  have h4:4∣n-3:=(ratio_iff n 3 (by omega)).mp (h 3)
  have h5:5∣n-4:=(ratio_iff n 4 (by omega)).mp (h 4)
  have a:=Nat.mod_eq_zero_of_dvd h2
  have b:=Nat.mod_eq_zero_of_dvd h3
  have c:=Nat.mod_eq_zero_of_dvd h4
  have d:=Nat.mod_eq_zero_of_dvd h5
  omega
theorem witness : ∀ k:Fin 5,(59:ℕ).choose k.val∣(59:ℕ).choose (k.val+1) := by
  intro k
  apply (ratio_iff 59 k.val (by have :=k.isLt; omega)).2
  fin_cases k <;> decide

#print axioms ratio_iff
#print axioms minimal
#print axioms witness
end LeanMathProofs.Range1901_1950.N1904
