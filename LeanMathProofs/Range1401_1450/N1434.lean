import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1434

def intervalAdjacent (c : ℕ → ℕ) : Prop := ∀ n, c (n+1)=c n+1 ∨ c n=c (n+1)+1

 theorem parity_alternates (c : ℕ → ℕ) (h : intervalAdjacent c) (n : ℕ) : c n % 2 = (c 0+n)%2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := h n
    rcases ht with ht | ht <;> omega

 theorem even_period (c : ℕ → ℕ) (h : intervalAdjacent c) (k : ℕ) (hp : c k=c 0) : k%2=0 := by
  have ht := parity_alternates c h k
  omega

 theorem two_color_model : intervalAdjacent (fun n => 1+n%2) := by
  intro n
  dsimp
  omega

#print axioms parity_alternates
#print axioms even_period
#print axioms two_color_model

end LeanMathProofs.Range1401_1450.N1434
