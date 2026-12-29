import Mathlib

/- CMS CLMC2025 B4. Square-root-or-add-three recursion: among starts 123–127 only 125 stays increasing.
   Exact Nat.sqrt test, universal growth and four decreasing witnesses. Official solution Q9. -/

namespace LeanMathProofs.Range1651_1700.N1651
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def step (n : ℕ) : ℕ := if (Nat.sqrt n)^2=n then Nat.sqrt n else n+3
def seq (c : ℕ) : ℕ → ℕ
| 0 => c
| n+1 => step (seq c n)
theorem square_residue (n : ℕ) : n^2%3≠2 := by
  rw [Nat.pow_mod]; have h := Nat.mod_lt n (by decide : 0<3)
  interval_cases (n%3) <;> decide
theorem never (n : ℕ) : seq 125 n=125+3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seq,ih,step,if_neg]
    · omega
    · intro H
      have h := square_residue (Nat.sqrt (125+3*n))
      rw [H] at h
      omega
theorem others : seq 123 8 < 123 ∧ seq 124 16 < 124 ∧ seq 126 7 < 126 ∧ seq 127 15 < 127 := by decide


theorem increasing (n : ℕ) : seq 125 n < seq 125 (n+1) := by rw [never,never]; omega

#print axioms increasing
#print axioms square_residue
#print axioms never
#print axioms others
end LeanMathProofs.Range1651_1700.N1651
