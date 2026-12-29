import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace LeanMathProofs.Range0751_0800.N0751
def P (N : ℕ) : ℕ := ∏ i ∈ Finset.range N, (2*i+3)
theorem product_odd (N : ℕ) : Odd (P N) := by
  induction N with
  | zero => exact ⟨0,by simp [P]⟩
  | succ n ih =>
    rw [P,Finset.prod_range_succ,← P]
    exact ih.mul ⟨n+1,by omega⟩
theorem arbitrary_length (N : ℕ) : ∃ s : ℕ, 0<s ∧ ∀ i<N, (2*i+3) ∣ s+i := by
  obtain ⟨k,hk⟩ := product_odd N
  refine ⟨k+2,by omega,?_⟩
  intro i hi
  have hD : (2*i+3) ∣ P N := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  have H : (2*i+3) ∣ 2*(k+2+i) := by
    have eq : 2*(k+2+i)=P N+(2*i+3) := by omega
    rw [eq]; exact dvd_add hD dvd_rfl
  have cop : Nat.Coprime (2*i+3) 2 := by
    rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
    omega
  exact cop.dvd_of_dvd_mul_left H
theorem first_four : 3∣159 ∧ 5∣160 ∧ 7∣161 ∧ 9∣162 := by decide
#print axioms product_odd
#print axioms arbitrary_length
#print axioms first_four
end LeanMathProofs.Range0751_0800.N0751
