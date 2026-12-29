import Lean
/- Source: https://www.m-hikari.com/imf-password2007/57-60-2007/parkIMF57-60-2007-1.pdf#page=2
Abbott-style subtraction algebra S1–S3. Derive triple subtraction reduction (a6). -/
namespace LeanMathProofs.Range0151_0200.N0192
structure SA (α : Type) where
  sub : α → α → α
  s1 : ∀ x y, sub x (sub y x) = x
  s2 : ∀ x y, sub x (sub x y) = sub y (sub y x)
  s3 : ∀ x y z, sub (sub x y) z = sub (sub x z) y
theorem triple {α} (A : SA α) (x y : α) :
    A.sub x (A.sub x (A.sub x y)) = A.sub x y := by
  rw [A.s2 x (A.sub x y), A.s3 x y, A.s1]
def witness : SA Bool where
  sub x y := x && !y
  s1 := by decide
  s2 := by decide
  s3 := by decide
#print axioms triple
#print axioms witness
end LeanMathProofs.Range0151_0200.N0192
