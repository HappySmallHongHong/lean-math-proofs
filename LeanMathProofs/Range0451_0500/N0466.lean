import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0466
open scoped BigOperators

def sequence (n : ℕ) : ℤ :=
  match n%6 with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => -1
  | 4 => -3
  | _ => -2

theorem recurrence (n : ℕ) : sequence (n+2)=sequence (n+1)-sequence n := by
  unfold sequence
  rw [show (n+2)%6=(n%6+2)%6 by omega,show (n+1)%6=(n%6+1)%6 by omega]
  have hm : n%6<6 := Nat.mod_lt _ (by decide)
  generalize n%6=i at hm ⊢
  interval_cases i <;> decide

theorem unique_sequence (f : ℕ → ℤ) (h0 : f 0=1) (h1 : f 1=3)
    (hrec : ∀ n, f (n+2)=f (n+1)-f n) : ∀ n, f n=sequence n := by
  have h : ∀ n, f n=sequence n ∧ f (n+1)=sequence (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      exact ⟨ih.2,by rw [hrec,recurrence,ih.1,ih.2]⟩
  exact fun n => (h n).1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem total (f : ℕ → ℤ) (h0 : f 0=1) (h1 : f 1=3)
    (hrec : ∀ n, f (n+2)=f (n+1)-f n) :
    ∑ i ∈ Finset.range 2009, f i =2 := by
  have h := unique_sequence f h0 h1 hrec
  simp_rw [h]
  decide +kernel

#print axioms recurrence
#print axioms unique_sequence
#print axioms total
end LeanMathProofs.Range0451_0500.N0466
