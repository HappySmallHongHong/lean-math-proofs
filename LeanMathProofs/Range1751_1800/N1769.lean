import Mathlib

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Feb 2025 Guts Q11.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/problems.pdf#page=2
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/solutions.pdf#page=5
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1769
open BigOperators

def fmod (x : ℕ) : ℕ := (x*x+100)%10000
def seq : ℕ → ℕ | 0 => 1 | n+1 => fmod (seq n)
theorem cycle : ∀ k, seq (k+22)=seq (k+2) := by
  intro k; induction k with
  | zero => decide
  | succ k ih => simpa only [Nat.succ_add,seq] using congrArg fmod ih
theorem final : seq 2025=3101 := by
  have h : ∀ j, seq (5+20*j)=seq 5 := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [show 5+20*(j+1)=(3+20*j)+22 by omega, cycle]
      simpa [show 3+20*j+2=5+20*j by omega] using ih
  rw [show (2025:ℕ)=5+20*101 by decide,h]; decide
theorem bridge (a : ℕ→ℕ) (h0:a 0=1) (hr:∀ n,a (n+1)=a n^2+100) : ∀ n,a n%10000=seq n := by
  intro n; induction n with
  | zero => simp [h0,seq]
  | succ n ih =>
    rw [hr,seq,fmod,pow_two,← ih]
    rw [Nat.add_mod, Nat.mul_mod]
    exact (Nat.add_mod _ _ _).symm
#print axioms cycle
#print axioms final
#print axioms bridge

end LeanMathProofs.Range1751_1800.N1769
