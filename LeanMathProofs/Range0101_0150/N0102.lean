import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace LeanMathProofs.Range0101_0150.N0102
private theorem parity_sum (u : List ℤ) (hu : ∀ x∈u, x=1 ∨ x= -1) :
    u.sum%2 = (u.length : ℤ)%2 := by
  induction u with
  | nil => simp
  | cons x u ih =>
    have hx := hu x (by simp)
    have hi := ih (fun z hz => hu z (by simp [hz]))
    simp only [List.sum_cons,List.length_cons,Nat.cast_succ]
    omega

-- Equal-duration legs alternate horizontal and vertical, hence the two counts
-- differ by at most one. A return forces both signed displacement sums to zero.
theorem solution (horizontal vertical : List ℤ)
    (hh : ∀ x∈horizontal, x=1 ∨ x= -1) (hv : ∀ x∈vertical, x=1 ∨ x= -1)
    (hcount : horizontal.length=vertical.length ∨
       horizontal.length=vertical.length+1 ∨ vertical.length=horizontal.length+1)
    (hreturn : horizontal.sum=0 ∧ vertical.sum=0) :
    4 ∣ horizontal.length+vertical.length := by
  have h1 := parity_sum horizontal hh
  have h2 := parity_sum vertical hv
  rw [hreturn.1] at h1
  rw [hreturn.2] at h2
  omega

-- An incomplete leg of fraction u in (0,1) cannot cancel an integral displacement.
theorem no_midleg_return (z : ℤ) (u : ℝ) (hu : 0<u) (hu' : u<1) :
    (z:ℝ)+u ≠ 0 ∧ (z:ℝ)-u ≠ 0 := by
  have hz : z≤ -1 ∨ z=0 ∨ 1≤z := by omega
  rcases hz with hz|rfl|hz
  · have hh : (z:ℝ)≤ -1 := by exact_mod_cast hz
    constructor <;> linarith
  · norm_num; linarith
  · have hh : 1≤(z:ℝ) := by exact_mod_cast hz
    constructor <;> linarith
end LeanMathProofs.Range0101_0150.N0102
#print axioms LeanMathProofs.Range0101_0150.N0102.solution
#print axioms LeanMathProofs.Range0101_0150.N0102.no_midleg_return
