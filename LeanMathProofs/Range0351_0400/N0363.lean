import Lean
/-! Neggers, Jun and Kim, d-algebras, three axioms, e.g.
https://dmlcz-proxy.ics.muni.cz/bitstream/handle/10338.dmlcz/129056/MathSlov_49-1999-3_2.pdf .
Unlike BH, no right zero law is required. Define the induced relation;
prove least element and antisymmetry, with finite nontransitive witness.
-/
namespace LeanMathProofs.Range0351_0400.N0363
structure DA (A : Type) where
  zero : A
  op : A → A → A
  self : ∀ x, op x x = zero
  zeroL : ∀ x, op zero x = zero
  anti : ∀ x y, op x y = zero → op y x = zero → x=y

variable {A : Type} (D : DA A)
def le (x y : A) := D.op x y = D.zero

theorem zeroDetect (x : A) : D.op x D.zero = D.zero ↔ x=D.zero := by
  constructor
  · intro h
    exact D.anti x D.zero h (D.zeroL x)
  · intro h
    rw [h,D.self]

theorem noTwoWayNonzero (x y : A) (h : x≠y) (hx : le D x y) : ¬ le D y x :=
  fun hy => h (D.anti x y hx hy)

def table (a b : Fin 4) : Fin 4 :=
  if a=0 ∨ a=b ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=3) then 0 else
  if a=1 ∧ b=0 then 2 else a

def model : DA (Fin 4) where
  zero := 0
  op := table
  self := by decide
  zeroL := by decide
  anti := by decide

theorem rightZeroFails : model.op 1 model.zero ≠ 1 := by decide
theorem nontransitive : model.op 1 2 = model.zero ∧ model.op 2 3 = model.zero ∧
    model.op 1 3 ≠ model.zero := by decide

#print axioms zeroDetect
#print axioms noTwoWayNonzero
#print axioms model
#print axioms rightZeroFails
#print axioms nontransitive
end LeanMathProofs.Range0351_0400.N0363
