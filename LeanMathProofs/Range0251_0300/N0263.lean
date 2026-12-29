import Lean
/-! Swamy and Rao, Almost distributive lattices (1981),
https://doi.org/10.1017/S1446788700018498 , Definition 1.1.
-/
namespace LeanMathProofs.Range0251_0300.N0263
structure ADL (A : Type) where
  zero : A
  join : A → A → A
  meet : A → A → A
  distR : ∀ x y z, meet (join x y) z = join (meet x z) (meet y z)
  distL : ∀ x y z, meet x (join y z) = join (meet x y) (meet x z)
  absorbR : ∀ x y, meet (join x y) y = y
  distJoin : ∀ x y z, join x (meet y z) = meet (join x y) (join x z)
  joinZero : ∀ x, join x zero = x
  zeroMeet : ∀ x, meet zero x = zero

variable {A : Type} (D : ADL A)
theorem meetZero (x : A) : D.meet x D.zero = D.zero := by
  have h := D.absorbR x D.zero
  rw [D.joinZero] at h
  exact h

theorem meetIdem (x : A) : D.meet x x = x := by
  have h := D.distJoin x D.zero D.zero
  rw [D.zeroMeet, D.joinZero] at h
  exact h.symm

theorem joinIdem (x : A) : D.join x x = x := by
  have h := D.distR x x x
  rw [D.absorbR, meetIdem D] at h
  exact h.symm

theorem joinOfMeets (x y : A) : D.join (D.meet x y) y = y := by
  have h := D.distR x y y
  rw [D.absorbR, meetIdem D] at h
  exact h.symm

theorem absorption (x y : A) : D.meet x (D.join x y) = x := by
  have h := D.distJoin x D.zero y
  rw [D.zeroMeet, D.joinZero] at h
  exact h.symm

def model : ADL (Fin 3) where
  zero := 0
  join := fun x y => if x = 0 then y else x
  meet := fun x y => if x = 0 then 0 else y
  distR := by decide
  distL := by decide
  absorbR := by decide
  distJoin := by decide
  joinZero := by decide
  zeroMeet := by decide

theorem noncomm : model.join 1 2 ≠ model.join 2 1 := by decide

#print axioms joinIdem
#print axioms meetIdem
#print axioms joinOfMeets
#print axioms absorption
#print axioms meetZero
#print axioms model
#print axioms noncomm
end LeanMathProofs.Range0251_0300.N0263
