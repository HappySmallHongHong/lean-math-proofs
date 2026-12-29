import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0301_0350.N0331
def q (A B C : ℝ) (n : ℕ) : ℝ := A*(n:ℝ)^2+B*n+C
def matchTerms (A B C : ℝ) (n m k : ℕ) : Prop :=
  ∀ i<k, q A B C (n+i)=Nat.fib (m+i)
theorem solution :
    (∀ A B C : ℝ, A≠0 → ∀ n m k, matchTerms A B C n m k → k≤4) ∧
    (∃ A B C : ℝ, A≠0 ∧ ∃ n m, matchTerms A B C n m 4) := by
  constructor
  · intro A B C _hA n m k h
    by_contra hk
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    have h3 := h 3 (by omega)
    have h4 := h 4 (by omega)
    simp only [q,Nat.add_zero,Nat.cast_add,Nat.cast_ofNat] at h0 h1 h2 h3 h4
    have f2 : (Nat.fib (m+2):ℝ)=Nat.fib (m+1)+Nat.fib m := by exact_mod_cast (Nat.fib_add_two (n := m)).trans (Nat.add_comm _ _)
    have f3 : (Nat.fib (m+3):ℝ)=Nat.fib (m+2)+Nat.fib (m+1) := by exact_mod_cast (Nat.fib_add_two (n := m+1)).trans (Nat.add_comm _ _)
    have f4 : (Nat.fib (m+4):ℝ)=Nat.fib (m+3)+Nat.fib (m+2) := by exact_mod_cast (Nat.fib_add_two (n := m+2)).trans (Nat.add_comm _ _)
    norm_num at h0 h1 h2 h3 h4
    have hd0 : (Nat.fib (m+3):ℝ)-3*Nat.fib (m+2)+3*Nat.fib (m+1)-Nat.fib m=0 := by
      linear_combination -h3+3*h2-3*h1+h0
    have hd1 : (Nat.fib (m+4):ℝ)-3*Nat.fib (m+3)+3*Nat.fib (m+2)-Nat.fib (m+1)=0 := by
      linear_combination -h4+3*h3-3*h2+h1
    have hf : (Nat.fib (m+1):ℝ)=0 := by linarith only [hd0,hd1,f2,f3,f4]
    have hp : 0<Nat.fib (m+1) := Nat.fib_pos.2 (by omega)
    exact (ne_of_gt hp) (by exact_mod_cast hf)
  · refine ⟨1/2,1/2,2,by norm_num,0,3,?_⟩
    intro i hi
    interval_cases i <;> norm_num [q,Nat.fib]
#print axioms solution
end LeanMathProofs.Range0301_0350.N0331
