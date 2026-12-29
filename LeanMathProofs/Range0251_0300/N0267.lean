import Mathlib.Tactic
namespace LeanMathProofs.Range0251_0300.N0267
def valid (a : ℕ → ℤ) : Prop := ∀ n, 4*a (n+1)^2-4*a n*a (n+1)+a n^2-1=0
private def next (a : ℤ) : ℤ := if a%4=1 then (a+1)/2 else (a-1)/2
private theorem next_prop (a : ℤ) (ha : a%2=1) :
    next a%2=1 ∧ (2*next a-a=1 ∨ 2*next a-a= -1) := by
  unfold next
  split <;> omega
private def seq (a : ℤ) : ℕ→ℤ
  | 0 => a
  | n+1 => next (seq a n)
theorem solution (a : ℤ) :
    (∃ s : ℕ→ℤ, valid s ∧ s 0=a) ↔ a%2=1 := by
  constructor
  · rintro ⟨s,h,rfl⟩
    have he : (2*s 1-s 0-1)*(2*s 1-s 0+1)=0 := by nlinarith [h 0]
    rcases mul_eq_zero.mp he with he|he <;> omega
  · intro ha
    have hodd (n : ℕ) : seq a n%2=1 := by
      induction n with
      | zero => exact ha
      | succ n ih => exact (next_prop _ ih).1
    refine ⟨seq a,?_,rfl⟩
    intro n
    change 4*next (seq a n)^2-4*seq a n*next (seq a n)+seq a n^2-1=0
    rcases (next_prop _ (hodd n)).2 with h|h
    · have hh : (2*next (seq a n)-seq a n)^2=1 := by rw [h]; norm_num
      nlinarith
    · have hh : (2*next (seq a n)-seq a n)^2=1 := by rw [h]; norm_num
      nlinarith
#print axioms solution
end LeanMathProofs.Range0251_0300.N0267
