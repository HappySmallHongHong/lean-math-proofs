import Lean
/-! Abbott orthoimplication algebra, Definition 1.4 in
https://www.austriaca.at/0xc1aa5572%200x001b2158.pdf .
The constant 1 is a two-sided unit/top in the appropriate implicational sense.
-/
namespace LeanMathProofs.Range0301_0350.N0305
structure OIA (A : Type) where
  one : A
  op : A → A → A
  self : ∀ x, op x x = one
  absorb : ∀ x y, op (op x y) x = x
  quasiComm : ∀ x y, op (op x y) y = op (op y x) x
  law : ∀ x y z, op x (op (op y x) z) = op x z

variable {A : Type} (O : OIA A)

theorem oneLeft (x : A) : O.op O.one x = x := by
  have h := O.absorb x x
  rw [O.self] at h
  exact h

theorem oneRight (x : A) : O.op x O.one = O.one := by
  have h := O.absorb O.one x
  rw [oneLeft O] at h
  exact h

theorem antisym (x y : A) (hx : O.op x y = O.one)
    (hy : O.op y x = O.one) : x = y := by
  have h := O.quasiComm x y
  rw [hx, hy, oneLeft O, oneLeft O] at h
  exact h.symm

def model : OIA Bool where
  one := true
  op := fun x y => !x || y
  self := by decide
  absorb := by decide
  quasiComm := by decide
  law := by decide

def join6 (a b : Fin 6) : Fin 6 := if a=0 then b else if b=0 ∨ a=b then a else 5
def meet6 (a b : Fin 6) : Fin 6 := if a=5 then b else if b=5 ∨ a=b then a else 0
def neg6 (a : Fin 6) : Fin 6 := if a=0 then 5 else if a=1 then 2 else if a=2 then 1
  else if a=3 then 4 else if a=4 then 3 else 0
def op6 (a b : Fin 6) : Fin 6 := join6 b (meet6 (neg6 a) (neg6 b))

def nonAbbottModel : OIA (Fin 6) where
  one := 5
  op := op6
  self := by decide
  absorb := by decide
  quasiComm := by decide
  law := by decide

theorem exchangeFails : nonAbbottModel.op 1 (nonAbbottModel.op 3 0) ≠
    nonAbbottModel.op 3 (nonAbbottModel.op 1 0) := by decide

#print axioms nonAbbottModel
#print axioms exchangeFails
#print axioms oneLeft
#print axioms oneRight
#print axioms antisym
#print axioms model
end LeanMathProofs.Range0301_0350.N0305
