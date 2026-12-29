import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0712
/-- The sequence indexed from zero, with term 0=2, term 1=5. -/
def seq : ℕ → ℕ
| 0 => 2
| 1 => 5
| n+2 => seq (n+1)*seq n
def exps : ℕ → ℕ × ℕ
| 0 => (1,0)
| 1 => (0,1)
| n+2 => ((exps (n+1)).1+(exps n).1,(exps (n+1)).2+(exps n).2)
lemma representation (n : ℕ) : seq n=2^(exps n).1*5^(exps n).2 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    rw [seq,exps,ih0,ih1,pow_add,pow_add]
    ring
set_option exponentiation.threshold 400 in
theorem solution : 10^233 ∣ seq 14 ∧ ¬ 10^234 ∣ seq 14 := by
  have h : exps 14=(233,377) := by decide
  rw [representation,h]
  change 10^233∣2^233*5^377 ∧ ¬ 10^234∣2^233*5^377
  have he : 2^233*5^377 = 10^233*5^144 := by
    rw [show 377=233+144 by decide,pow_add,← mul_assoc,← mul_pow]
    rfl
  rw [he]
  constructor
  · exact dvd_mul_right _ _
  · intro h
    rw [show (10:ℕ)^234=10^233*10 by rw [pow_succ]] at h
    have h' : 10∣5^144 := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h
    exact (by decide : ¬ 10∣5^144) h'
#print axioms solution
end LeanMathProofs.Range0701_0750.N0712
