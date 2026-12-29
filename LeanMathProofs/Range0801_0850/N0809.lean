import Mathlib.Tactic
/-! CMS COMC 2015 B1, official solution p.3:
https://cms.math.ca/wp-content/uploads/2024/06/comc2015-official-solutions-en.pdf#page=3
The second largest positive divisor is the greatest proper positive divisor. -/
namespace LeanMathProofs.Range0801_0850.N0809
def SecondLargest (n d : ℕ) : Prop :=
  0 < d ∧ d < n ∧ d ∣ n ∧ ∀ e : ℕ, 0 < e → e < n → e ∣ n → e ≤ d

theorem upper (n : ℕ) (h : SecondLargest n 35) : n ≤ 175 := by
  rcases h with ⟨_, hn, ⟨k,hk⟩, hmax⟩
  have hk0 : 0 < k := by omega
  have he : 0 < 7*k := by omega
  have hel : 7*k < n := by omega
  have hed : 7*k ∣ n := ⟨5, by omega⟩
  have := hmax (7*k) he hel hed
  omega
theorem attained : SecondLargest 175 35 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro e ep en hd
  obtain ⟨k,hk⟩ := hd
  by_contra! hn
  have hk2 : 2≤k := by
    by_contra! h
    interval_cases k <;> omega
  have hk4 : k≤4 := by
    by_contra! h
    have he := Nat.mul_le_mul (show 36≤e by omega) (show 5≤k by omega)
    omega
  interval_cases k <;> omega
#print axioms upper
#print axioms attained
end LeanMathProofs.Range0801_0850.N0809
