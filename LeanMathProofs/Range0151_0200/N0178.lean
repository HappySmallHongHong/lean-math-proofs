import Lean
/- Source: https://www.mdpi.com/2075-1680/6/3/25 (definition of idempotent aggregation function).
Finite-chain binary specialization. Prove internality and closure under
pointwise composition of idempotent aggregation functions.
-/
namespace LeanMathProofs.Range0151_0200.N0178
structure IA (n : Nat) where
  f : Fin (n+1) → Fin (n+1) → Fin (n+1)
  mono : ∀ a b c d, a≤c → b≤d → f a b ≤ f c d
  bottom : f 0 0=0
  top : f (Fin.last n) (Fin.last n)=Fin.last n
  idem : ∀ x, f x x=x
theorem internal {n} (A : IA n) (x y l u : Fin (n+1))
    (hlx : l≤x) (hly : l≤y) (hxu : x≤u) (hyu : y≤u) :
    l≤A.f x y ∧ A.f x y≤u := by
  have h₁ := A.mono l l x y hlx hly
  have h₂ := A.mono x y u u hxu hyu
  rw [A.idem] at h₁ h₂
  exact ⟨h₁,h₂⟩
def compose {n} (A B C : IA n) : IA n where
  f x y := A.f (B.f x y) (C.f x y)
  mono := by intro a b c d h1 h2; exact A.mono _ _ _ _ (B.mono _ _ _ _ h1 h2) (C.mono _ _ _ _ h1 h2)
  bottom := by rw [B.bottom,C.bottom,A.bottom]
  top := by rw [B.top,C.top,A.top]
  idem := by intro x; rw [B.idem,C.idem,A.idem]
def witness : IA 2 where
  f x y := if x≤y then x else y
  mono := by decide
  bottom := by decide
  top := by decide
  idem := by decide
#print axioms internal
#print axioms compose
#print axioms witness
end LeanMathProofs.Range0151_0200.N0178
