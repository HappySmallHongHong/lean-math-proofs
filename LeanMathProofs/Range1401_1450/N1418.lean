import Mathlib
open scoped BigOperators
open Finset
namespace LeanMathProofs.Range1401_1450.N1418
def f (a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n+2 => a*f a b (n+1)+b*f a b n
def l (a b : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => a
  | n+2 => a*l a b (n+1)+b*l a b n
theorem lucas_next (a b : ℂ) (n : ℕ) :
    l a b (n+1) = f a b (n+2) + b*f a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [l,f]
  | one => simp [l,f]; ring
  | more n h0 h1 =>
    rw [show n+2+1 = (n+1)+2 by omega, l, h1, h0]
    simp only [f]
    ring
#print axioms lucas_next
theorem discriminant_identity (a b : ℂ) (_h : a^2+4*b ≠ 0) (n : ℕ) :
    (a^2+4*b)*f a b (n+1) = l a b (n+2)+b*l a b n := by
  cases n with
  | zero => simp [f,l]; ring
  | succ n =>
    rw [lucas_next, lucas_next]
    change (a^2+4*b)*f a b (n+2) = f a b (n+4)+b*f a b (n+2)+b*(f a b (n+2)+b*f a b n)
    simp only [f]
    ring
#print axioms discriminant_identity
end LeanMathProofs.Range1401_1450.N1418
