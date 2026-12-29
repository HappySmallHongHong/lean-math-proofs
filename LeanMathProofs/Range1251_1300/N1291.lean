import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1291
open scoped BigOperators
-- Belkhir, Integers 25 (2025), A57, Prop.4 p.6.
theorem solution (p : ℕ) (L : ℕ → ℤ)
    (hL0 : ∀ n ≤ p, L n=1)
    (hL : ∀ k, L (k+p+1)=L (k+p)+L k+(p:ℤ))
    (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), L i) =
      L (n+p+1)-((n:ℤ)+1)*(p:ℤ)-1 := by
  induction n with
  | zero =>
      rw [Finset.sum_range_one, hL 0]
      rw [hL0 0 (by omega), show 0+p=p by omega, hL0 p le_rfl]
      ring
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, hL (n+1)]
      push_cast
      rw [show n+1+p=n+p+1 by omega]
      ring
#print axioms solution
end LeanMathProofs.Range1251_1300.N1291
