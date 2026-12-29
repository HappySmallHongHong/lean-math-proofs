import Lean
/-! Chajda and Kühr, Basic algebras, Definition 2 and Theorem 4,
https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1846-01.pdf .
Four independent equations generalize MV algebras; associative addition
implies a comparison law. The finite orthomodular witness is noncommutative.
-/
namespace LeanMathProofs.Range0251_0300.N0285
structure BA (A : Type) where
  zero : A
  neg : A → A
  add : A → A → A
  zeroR : ∀ x, add x zero = x
  invol : ∀ x, neg (neg x) = x
  law3 : ∀ x y, add (neg (add (neg x) y)) y = add (neg (add (neg y) x)) x
  law4 : ∀ x y z, add (neg (add (neg (add (neg (add x y)) y)) z)) (add x z) = neg zero

variable {A : Type} (B : BA A)
theorem comparison (x y : A) : B.add (B.add (B.neg (B.add x y)) y) x = B.neg B.zero := by
  have h := B.law4 x y B.zero
  rw [B.zeroR, B.invol, B.zeroR] at h
  exact h

theorem associativeComparison (hAssoc : ∀ x y z : A, B.add (B.add x y) z = B.add x (B.add y z))
    (x y : A) : B.add (B.neg (B.add x y)) (B.add y x) = B.neg B.zero := by
  rw [← hAssoc]
  exact comparison B x y

def join6 (a b : Fin 6) : Fin 6 := if a=0 then b else if b=0 ∨ a=b then a else 5
def meet6 (a b : Fin 6) : Fin 6 := if a=5 then b else if b=5 ∨ a=b then a else 0
def neg6 (a : Fin 6) : Fin 6 := if a=0 then 5 else if a=1 then 2 else if a=2 then 1
  else if a=3 then 4 else if a=4 then 3 else 0
def add6 (a b : Fin 6) : Fin 6 := join6 (meet6 a (neg6 b)) b
def model : BA (Fin 6) where
  zero := 0
  neg := neg6
  add := add6
  zeroR := by decide
  invol := by decide
  law3 := by decide
  law4 := by decide

theorem notCommutative : model.add 1 3 ≠ model.add 3 1 := by decide

#print axioms comparison
#print axioms associativeComparison
#print axioms model
#print axioms notCommutative
end LeanMathProofs.Range0251_0300.N0285
