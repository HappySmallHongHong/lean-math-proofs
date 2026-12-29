import Lean
/-! Pseudo-BE algebra, Definition 6 in
https://pisrt.org/psr-press/journals/oms/01-vol-4-2020-issue-1/on-a-generalization-of-ku-algebras-pseudo-ku-algebras/ .
Two operations obey mixed exchange and agree at the distinguished unit.
This is strictly broader than antisymmetric pseudo-KU; a nonantisymmetric
model is exhibited.
-/
namespace LeanMathProofs.Range0351_0400.N0373
structure PBE (A : Type) where
  one : A
  op : A → A → A
  cop : A → A → A
  diag : ∀ x, op x x=one ∧ cop x x=one
  top : ∀ x, op x one=one ∧ cop x one=one
  left : ∀ x, op one x=x ∧ cop one x=x
  exchange : ∀ x y z, op x (cop y z)=cop y (op x z)
  agree : ∀ x y, op x y=one ↔ cop x y=one

variable {A : Type} (P : PBE A)
theorem mixedPeirce (x y : A) : P.op x (P.cop y x) = P.one := by
  rw [P.exchange,(P.diag x).1,(P.top y).2]

theorem mixedPeirceDual (x y : A) : P.cop x (P.op y x) = P.one := by
  rw [← P.exchange,(P.diag x).2,(P.top y).1]

theorem exchangeClosure (x y z : A) (h : P.op x y=P.one) :
    P.cop z (P.op x y)=P.one := by rw [h,(P.top z).2]

def imp (a b : Fin 3) : Fin 3 := if a=0 then b else 0

def model : PBE (Fin 3) where
  one := 0
  op := imp
  cop := imp
  diag := by decide
  top := by decide
  left := by decide
  exchange := by decide
  agree := by decide

theorem notAntisym : model.op 1 2 = model.one ∧ model.op 2 1 = model.one ∧ (1 : Fin 3) ≠ 2 := by decide

#print axioms mixedPeirce
#print axioms mixedPeirceDual
#print axioms exchangeClosure
#print axioms model
#print axioms notAntisym
end LeanMathProofs.Range0351_0400.N0373
