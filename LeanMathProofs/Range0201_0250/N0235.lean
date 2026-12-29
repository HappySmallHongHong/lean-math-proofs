import Lean
/- Source: https://www.ism.ac.jp/editsec/aism/pdf/062_4_0747.pdf#page=20
Dawid separoid P1–P5 on a join-semilattice. Derive two-sided decomposition
and the standard contraction equivalence.
-/
namespace LeanMathProofs.Range0201_0250.N0235
structure Sep (α : Type) where
  le : α→α→Prop
  join : α→α→α
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y→le y z→le x z
  anti : ∀ x y, le x y→le y x→x=y
  upper : ∀ x y, le x (join x y)∧le y (join x y)
  least : ∀ x y z, le x z→le y z→le (join x y) z
  I : α→α→α→Prop
  p1 : ∀ x y,I x y x
  p2 : ∀ x y z,I x y z→I y x z
  p3 : ∀ x y z w,I x y z→le w y→I x w z
  p4 : ∀ x y z w,I x y z→le w y→I x y (join z w)
  p5 : ∀ x y z w,I x y z→I x w (join y z)→I x (join y w) z
theorem joinComm {α} (S : Sep α) (a b : α) : S.join a b=S.join b a := by
  exact S.anti _ _ (S.least _ _ _ (S.upper b a).2 (S.upper b a).1)
    (S.least _ _ _ (S.upper a b).2 (S.upper a b).1)
theorem contractionIff {α} (S : Sep α) (x y z w : α) :
    S.I x (S.join y w) z ↔ S.I x y z ∧ S.I x w (S.join y z) := by
  constructor
  · intro h
    refine ⟨S.p3 _ _ _ _ h (S.upper y w).1,?_⟩
    have h' := S.p4 _ _ _ _ h (S.upper y w).1
    rw [joinComm S z y] at h'
    exact S.p3 _ _ _ _ h' (S.upper y w).2
  · intro h; exact S.p5 _ _ _ _ h.1 h.2
def witness : Sep Bool where
  le x y := x=false ∨ y=true
  join := Bool.or
  refl := by decide
  trans := by decide
  anti := by decide
  upper := by decide
  least := by decide
  I x y z := x=false ∨ y=false ∨ z=true
  p1 := by decide
  p2 := by decide
  p3 := by decide
  p4 := by decide
  p5 := by decide
#print axioms joinComm
#print axioms contractionIff
#print axioms witness
end LeanMathProofs.Range0201_0250.N0235
