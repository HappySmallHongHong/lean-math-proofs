import Mathlib
namespace LeanMathProofs.Range1401_1450.N1404
/-- Bradshaw et al., JIS 28 (2025), Proposition 2.
Arithmetic derivative is characterized by its Leibniz rule and prime values. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2
theorem commuting_input_odd (D : ℕ → ℕ)
    (hD : ∀ m n, D (m*n) = D m*n + m*D n)
    (hp : ∀ p, Nat.Prime p → D p = 1)
    (n : ℕ) (hn : 0 < n) (h : D (collatz n) = collatz (D n)) :
    n % 2 = 1 := by
  by_contra he
  have hne : n % 2 = 0 := by omega
  obtain ⟨m,hm⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
  have hp2 := hp 2 Nat.prime_two
  rw [hm, hD, hp2] at h
  have hn' : 0 < m := by omega
  have hcm : collatz (2*m) = m := by simp [collatz]
  rw [hcm] at h
  unfold collatz at h
  split at h <;> omega
#print axioms commuting_input_odd
end LeanMathProofs.Range1401_1450.N1404
