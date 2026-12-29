import Lean
/-! Stallings pregroups, partial multiplication P1–P5, see
https://www.sciencedirect.com/science/article/pii/S0747717120300845
Definition 2.1. Distinct from Lambek's ordered pregroup grammars.
Cancellation and domain recovery are derived. -/
namespace LeanMathProofs.Range0451_0500.N0498
structure PG (A : Type) where
  one : A
  inv : A→A
  mul : A→A→A
  D : A→A→Prop
  invol : ∀ x, inv (inv x)=x
  unit : ∀ x, D one x ∧ D x one ∧ mul one x=x ∧ mul x one=x
  inverse : ∀ x, D x (inv x) ∧ D (inv x) x ∧ mul x (inv x)=one ∧ mul (inv x) x=one
  rev : ∀ x y, D x y→D (inv y) (inv x) ∧ inv (mul x y)=mul (inv y) (inv x)
  assocDom : ∀ x y z, D x y→D y z→(D (mul x y) z ↔ D x (mul y z))
  assoc : ∀ x y z, D x y→D y z→D (mul x y) z→mul (mul x y) z=mul x (mul y z)
  localLaw : ∀ x y z t, D x y→D y z→D z t→D (mul x y) z ∨ D (mul y z) t
variable {A : Type} (P : PG A)
theorem recover (x y : A) (h : P.D x y) :
    P.D (P.inv x) (P.mul x y) ∧ P.mul (P.inv x) (P.mul x y)=y := by
  have h1 := (P.inverse x).2.1
  have h2 : P.D (P.mul (P.inv x) x) y := by rw [(P.inverse x).2.2.2]; exact (P.unit y).1
  have h3 := (P.assocDom (P.inv x) x y h1 h).mp h2
  have h4:=P.assoc (P.inv x) x y h1 h h2
  rw [(P.inverse x).2.2.2,(P.unit y).2.2.1] at h4
  exact ⟨h3,h4.symm⟩
theorem leftCancel (x y z : A) (hy : P.D x y) (hz : P.D x z)
    (h : P.mul x y=P.mul x z) : y=z := by
  rw [← (recover P x y hy).2,← (recover P x z hz).2,h]
abbrev dom (x y : Fin 3) := x=0 ∨ y=0 ∨ x=y
def prod (x y : Fin 3) : Fin 3 := if x=0 then y else if y=0 then x else 0
def model : PG (Fin 3) where
  one:=0
  inv:=id
  mul:=prod
  D:=dom
  invol:=by decide
  unit:=by decide
  inverse:=by decide
  rev:=by decide
  assocDom:=by decide
  assoc:=by decide
  localLaw:=by decide
theorem notTotal : ¬ model.D 1 2 := by change ¬ dom 1 2; decide
#print axioms recover
#print axioms leftCancel
#print axioms model
#print axioms notTotal
end LeanMathProofs.Range0451_0500.N0498
