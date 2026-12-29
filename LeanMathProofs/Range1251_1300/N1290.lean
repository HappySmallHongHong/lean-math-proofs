import Mathlib.Tactic

namespace LeanMathProofs.Range1251_1300.N1290
-- Belkhir, Integers 25 (2025), A57, Prop.3, p.6, using exact recurrences (1)/(3).
theorem solution (p : ℕ) (L F : ℕ → ℤ)
    (hL0 : ∀ n ≤ p, L n=1)
    (hF0 : ∀ n : ℕ, 1 ≤ n → n ≤ p+1 → F n=1)
    (hL : ∀ n, L (n+p+1)=L (n+p)+L n+(p:ℤ))
    (hF : ∀ n, 1 ≤ n → F (n+p+1)=F (n+p)+F n)
    (n : ℕ) : L n = ((p:ℤ)+1)*F (n+1)-(p:ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ p
    · rw [hL0 _ hn, hF0 _ (by omega) (by omega)]
      ring
    · let k := n-(p+1)
      have hk : k+p+1=n := by dsimp [k]; omega
      have h1 := hL k
      rw [hk] at h1
      have h2 := hF (k+1) (by omega)
      rw [show k+1+p+1=n+1 by omega, show k+1+p=k+p+1 by omega, hk] at h2
      have h3 := ih (k+p) (by omega)
      have h4 := ih k (by omega)
      rw [h1, h2, h3, h4, hk]
      ring
#print axioms solution
end LeanMathProofs.Range1251_1300.N1290
