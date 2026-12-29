import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Cast.Lemmas
namespace LeanMathProofs.Range0201_0250.N0209
theorem bmo2023_r1_q2 (a : ℕ → ℤ)
    (h : ∀ i, a (i+2)=2*a (i+1)-a i ∨ a (i+2)=2*a i-a (i+1))
    (hcon : a 2024-a 2023=1∨a 2024-a 2023= -1) :
    a 1-a 0=1∨a 1-a 0= -1 := by
  have hd (i : ℕ) : a 1-a 0∣a (i+1)-a i := by
    induction i with
    | zero => exact dvd_refl _
    | succ i ih =>
      obtain ⟨k,hk⟩ := ih
      rcases h i with h1|h2
      · exact ⟨k,by rw [show i+1+1=i+2 by omega,h1]; nlinarith⟩
      · exact ⟨-2*k,by rw [show i+1+1=i+2 by omega,h2]; nlinarith⟩
  have hdiv : a 1-a 0∣(1:ℤ) := by
    have hh := hd 2023
    rcases hcon with he|he
    · rw [he] at hh
      exact hh
    · rw [he] at hh
      simpa using hh
  by_cases hnon : 0≤a 1-a 0
  · exact Or.inl (Int.eq_one_of_dvd_one hnon hdiv)
  · have hneg : -(a 1-a 0)∣(1:ℤ) := by
      obtain ⟨k,hk⟩ := hdiv
      exact ⟨-k,by nlinarith⟩
    have hh := Int.eq_one_of_dvd_one (by omega : 0≤ -(a 1-a 0)) hneg
    exact Or.inr (by omega)
#print axioms bmo2023_r1_q2
end LeanMathProofs.Range0201_0250.N0209
