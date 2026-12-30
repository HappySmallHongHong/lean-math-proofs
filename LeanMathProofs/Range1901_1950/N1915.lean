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
/-! Official HMMT 2026-nov-thmQ5. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/thm/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/thm/solutions.pdf#page=3 -/
namespace LeanMathProofs.Range1901_1950.N1915
open BigOperators

def len (m:ℕ)(n:ℕ):ℚ := ((2026:ℚ)+m)/(n+1)-m
theorem recurrence (m n:ℕ) (hn:0<n) : len m n = (n:ℚ)/(n+1)*(len m (n-1)-(m:ℚ)/n) := by
  have h:((n-1:ℕ):ℚ)+1=n:=by exact_mod_cast (Nat.sub_add_cancel hn)
  have hnq:(n:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hn)
  have hnq1:(n:ℚ)+1≠0:=by positivity
  unfold len
  rw [h]
  field_simp
  ring
theorem integer_iff (m n:ℕ) : (∃ z:ℤ,len m n=(z:ℚ)) ↔ n+1∣2026+m := by
  constructor
  · rintro ⟨z,hz⟩
    have hn:((n:ℚ)+1)≠0:=by positivity
    have h:((2026:ℚ)+m)/(n+1)=(z:ℚ)+m:=by unfold len at hz; linarith
    have h':(2026:ℚ)+m=((z:ℚ)+m)*((n:ℚ)+1):=(div_eq_iff hn).mp h
    have hz': (2026:ℤ)+m=(z+m)*(n+1):=by exact_mod_cast h'
    have hd:(↑(n+1):ℤ)∣(↑(2026+m):ℤ):=by exact ⟨z+m,by push_cast; rw [hz']; ring⟩
    exact_mod_cast hd
  · rintro ⟨k,hk⟩
    refine ⟨(k:ℤ)-m,?_⟩
    have h:(2026:ℚ)+m=((n:ℚ)+1)*k:=by exact_mod_cast hk
    unfold len; rw [h]; push_cast
    field_simp
theorem minimum (m:ℕ) (hm:0<m) (h:∀ n:Fin 6,∃ z:ℤ,len m (n.val+1)=(z:ℚ)):74≤m := by
  have h2:2∣2026+m:=(integer_iff m 1).mp (h 0)
  have h3:3∣2026+m:=(integer_iff m 2).mp (h 1)
  have h4:4∣2026+m:=(integer_iff m 3).mp (h 2)
  have h5:5∣2026+m:=(integer_iff m 4).mp (h 3)
  have h6:6∣2026+m:=(integer_iff m 5).mp (h 4)
  have h7:7∣2026+m:=(integer_iff m 6).mp (h 5)
  have a:=Nat.mod_eq_zero_of_dvd h2
  have b:=Nat.mod_eq_zero_of_dvd h3
  have c:=Nat.mod_eq_zero_of_dvd h4
  have d:=Nat.mod_eq_zero_of_dvd h5
  have e:=Nat.mod_eq_zero_of_dvd h6
  have f:=Nat.mod_eq_zero_of_dvd h7
  omega
theorem witness : ∀ n:Fin 6,∃ z:ℤ,len 74 (n.val+1)=(z:ℚ) := by
  intro n
  apply (integer_iff _ _).2
  fin_cases n <;> decide

#print axioms recurrence
#print axioms integer_iff
#print axioms minimum
#print axioms witness
end LeanMathProofs.Range1901_1950.N1915
