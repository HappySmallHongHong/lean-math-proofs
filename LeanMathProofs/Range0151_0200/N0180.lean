import Lean
/- Source: https://www.mdpi.com/2078-2489/5/2/219 (section 4.2) and
https://sonar.rero.ch/documents/326570/files/2023INF016.pdf#page=80
One extraction-operator reduct of information algebra (nullity, absorption,
combination). Prove operator idempotence and monotonicity under information order.
-/
namespace LeanMathProofs.Range0151_0200.N0180
structure IE (α : Type) where
  mul : α → α → α
  zero : α
  one : α
  eps : α → α
  comm : ∀ x y, mul x y = mul y x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  idem : ∀ x, mul x x = x
  unit : ∀ x, mul x one = x
  null : ∀ x, mul x zero = zero
  epsZero : eps zero = zero
  absorption : ∀ x, mul (eps x) x = x
  combination : ∀ x y, eps (mul (eps x) y) = mul (eps x) (eps y)
theorem epsOne {α} (E : IE α) : E.eps E.one = E.one := by
  simpa only [E.unit] using E.absorption E.one
theorem epsIdem {α} (E : IE α) (x : α) : E.eps (E.eps x) = E.eps x := by
  simpa only [E.unit,epsOne E] using E.combination x E.one
theorem epsMono {α} (E : IE α) (x y : α) (h : E.mul x y = y) :
    E.mul (E.eps x) (E.eps y) = E.eps y := by
  have h' : E.mul (E.eps x) y = y := by rw [← h, ← E.assoc, E.absorption, h]
  have hc := E.combination x y
  rwa [h',Eq.comm] at hc
def witness : IE Bool where
  mul := Bool.or
  zero := true
  one := false
  eps := id
  comm := by decide
  assoc := by decide
  idem := by decide
  unit := by decide
  null := by decide
  epsZero := by decide
  absorption := by decide
  combination := by decide
#print axioms epsOne
#print axioms epsIdem
#print axioms epsMono
#print axioms witness
end LeanMathProofs.Range0151_0200.N0180
