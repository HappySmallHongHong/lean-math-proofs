import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0640

def repunit : ℕ → ℕ
  | 0 => 0
  | n+1 => 10*repunit n+1

theorem residue (n : ℕ) : repunit (n+2)%4=3 := by
  rw [repunit,repunit]
  omega

theorem no_square (n k : ℕ) (hn : 0<n) : repunit (2*n) ≠ k^2 := by
  intro h
  have hr : repunit (2*n)%4=3 := by
    rw [show 2*n=(2*n-2)+2 by omega]
    exact residue _
  rw [h] at hr
  have hs : k^2%4=(k%4)^2%4 := by simp [pow_two,Nat.mul_mod]
  rw [hs] at hr
  have hh : k%4<4 := Nat.mod_lt _ (by decide)
  generalize k%4=r at hr hh
  interval_cases r <;> norm_num at hr

#print axioms residue
#print axioms no_square
end LeanMathProofs.Range0601_0650.N0640
