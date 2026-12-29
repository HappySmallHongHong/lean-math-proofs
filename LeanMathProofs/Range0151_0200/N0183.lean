import Lean
/- Source: https://www-users.york.ac.uk/~varg1/ysautumn2011.pdf#page=4
Four left-restriction identities on a semigroup. Projections form an idempotent
commutative subsemigroup, with projection closure. -/
namespace LeanMathProofs.Range0151_0200.N0183
structure LRS (α : Type) where
  mul : α → α → α
  p : α → α
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  left : ∀ x, mul (p x) x = x
  pComm : ∀ x y, mul (p x) (p y) = mul (p y) (p x)
  pProd : ∀ x y, p (mul (p x) y) = mul (p x) (p y)
  slide : ∀ x y, mul x (p y) = mul (p (mul x y)) x
theorem pIdemMul {α} (S : LRS α) (x : α) : S.mul (S.p x) (S.p x) = S.p x := by
  have h := S.pProd x x
  simpa only [S.left] using h.symm
theorem pIdem {α} (S : LRS α) (x : α) : S.p (S.p x) = S.p x := by
  have h := S.pProd x (S.p x)
  rw [pIdemMul S x, S.pComm x (S.p x), S.left] at h
  exact h
theorem pClosed {α} (S : LRS α) (x y : α) :
    S.p (S.mul (S.p x) (S.p y)) = S.mul (S.p x) (S.p y) := by
  rw [S.pProd,pIdem S]
def witness : LRS Bool where
  mul := Bool.and
  p := id
  assoc := by decide
  left := by decide
  pComm := by decide
  pProd := by decide
  slide := by decide
#print axioms pIdemMul
#print axioms pIdem
#print axioms pClosed
#print axioms witness
end LeanMathProofs.Range0151_0200.N0183
