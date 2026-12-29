import Mathlib.Data.Fintype.Basic
/-! Cattaneo, Dalla Chiara, Giuntini and Paoli, Quantum Logic and
Nonclassical Logics, Handbook of Quantum Logic (2009), printed pp.164–165.
https://ndl.ethernet.edu.et/bitstream/123456789/39906/1/89pdf.pdf#page=176
Definition 47: commutativity and associativity encoded equivalently by swapAssoc
with the neutral element; negZero is their consequence and included explicitly. Derived operation is the source's cap-like operation
(a ⊕ b') ⊙ b. Finite model is the six-element horizontal sum of Boolean
blocks, not an MV-algebra. -/
namespace LeanMathProofs.Range0651_0700.N0671
def cap {X : Type*} (add : X → X → X) (neg : X → X) (a b : X) : X :=
  neg (add (neg (add a (neg b))) (neg b))
structure QMV (X : Type*) where
  add : X → X → X
  neg : X → X
  zero : X
  one : X
  swapAssoc : ∀ a b c, add a (add b c) = add (add b a) c
  comp : ∀ a, add a (neg a) = one
  neutral : ∀ a, add a zero = a
  top : ∀ a, add a one = one
  invol : ∀ a, neg (neg a) = a
  negZero : neg zero = one
  distinct : zero ≠ one
  qmv : ∀ a b c, add a (cap add neg (cap add neg (neg a) b) (cap add neg c (neg a))) =
      cap add neg (add a b) (add a c)

variable {X : Type*}
theorem comm (Q : QMV X) (a b : X) : Q.add a b = Q.add b a := by
  simpa only [Q.neutral] using Q.swapAssoc a b Q.zero
theorem assoc (Q : QMV X) (a b c : X) :
    Q.add a (Q.add b c) = Q.add (Q.add a b) c := by
  rw [Q.swapAssoc, comm Q b a]
theorem capSelf (Q : QMV X) (a : X) : cap Q.add Q.neg a a = a := by
  have h : Q.neg Q.one = Q.zero := by rw [← Q.negZero, Q.invol]
  unfold cap
  rw [Q.comp, h, comm Q Q.zero, Q.neutral, Q.invol]

abbrev A := Fin 6
def neg (x : A) : A := if x = 0 then 5 else if x = 5 then 0
  else if x = 1 then 2 else if x = 2 then 1 else if x = 3 then 4 else 3
def join (x y : A) : A := if x = 0 then y else if y = 0 ∨ x = y then x else 5

def model : QMV A where
  add := join
  neg := neg
  zero := 0
  one := 5
  swapAssoc := by decide
  comp := by decide
  neutral := by decide
  top := by decide
  invol := by decide
  negZero := by decide
  distinct := by decide
  qmv := by decide

theorem noncommutative : cap model.add model.neg 1 3 ≠ cap model.add model.neg 3 1 := by decide
#print axioms comm
#print axioms assoc
#print axioms capSelf
#print axioms model
#print axioms noncommutative
end LeanMathProofs.Range0651_0700.N0671
