import Lean
/-! Hardegree quasi-implication algebra, Definition 5.1 (QSIA) in
https://arxiv.org/abs/quant-ph/0310062 .
Three Sasaki-implication laws yield left nesting idempotence and
coinciding mixed squares. Not the Abbott implication system.
-/
namespace LeanMathProofs.Range0301_0350.N0310
structure QSIA (A : Type) where
  op : A → A → A
  absorb : ∀ x y, op (op x y) x = x
  mixed : ∀ x y z, op (op x y) (op x z) = op (op y x) (op y z)
  symmetry : ∀ x y, op (op (op x y) (op y x)) x = op (op (op y x) (op x y)) y

variable {A : Type} (Q : QSIA A)
theorem repeatedAntecedent (x y : A) : Q.op x (Q.op x y) = Q.op x y := by
  have h := Q.absorb (Q.op x y) x
  rw [Q.absorb x y] at h
  exact h

theorem oppositeSquare (x y : A) : Q.op (Q.op y x) (Q.op y x) = Q.op x x := by
  have h := Q.mixed (Q.op x y) x x
  rw [Q.absorb x y, repeatedAntecedent Q] at h
  have h' := Q.mixed x y x
  rw [← h'] at *
  exact h.symm

def model : QSIA Bool where
  op := fun x y => !x || y
  absorb := by decide
  mixed := by decide
  symmetry := by decide

def join6 (a b : Fin 6) : Fin 6 := if a=0 then b else if b=0 ∨ a=b then a else 5
def meet6 (a b : Fin 6) : Fin 6 := if a=5 then b else if b=5 ∨ a=b then a else 0
def neg6 (a : Fin 6) : Fin 6 := if a=0 then 5 else if a=1 then 2 else if a=2 then 1
  else if a=3 then 4 else if a=4 then 3 else 0
def sasaki (a b : Fin 6) : Fin 6 := join6 (neg6 a) (meet6 a b)

def nonAbbottModel : QSIA (Fin 6) where
  op := sasaki
  absorb := by decide
  mixed := by decide
  symmetry := by decide

theorem quasiCommFails : nonAbbottModel.op (nonAbbottModel.op 1 3) 3 ≠
    nonAbbottModel.op (nonAbbottModel.op 3 1) 1 := by decide

#print axioms nonAbbottModel
#print axioms quasiCommFails
#print axioms repeatedAntecedent
#print axioms oppositeSquare
#print axioms model
end LeanMathProofs.Range0301_0350.N0310
