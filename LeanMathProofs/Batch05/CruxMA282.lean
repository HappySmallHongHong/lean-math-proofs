import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace CruxMA282
private theorem parity (x : ℤ) : (2:ℤ) ∣ x*(3*x-1) := by
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod]
  by_cases h : x%2=0
  · simp [h]
  · have h1 : (3*x-1)%2=0 := by omega
    simp [h1]
def f (n : ℕ) : ℤ := 2^(2*n+5)+9*(n:ℤ)^2+3*n+4
theorem divisible (n : ℕ) : (18:ℤ) ∣ f n := by
  induction n with
  | zero => norm_num [f]
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨m,hm⟩ := parity n
    refine ⟨4*k-m,?_⟩
    unfold f at *
    rw [show 2*(n+1)+5=2*n+5+2 by omega,pow_add]
    push_cast
    linear_combination 4*hk - 9*hm
end CruxMA282
#print axioms CruxMA282.divisible
