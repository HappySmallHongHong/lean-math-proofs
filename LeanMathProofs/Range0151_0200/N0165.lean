import Lean
/- Source: https://www.cs.drexel.edu/~csg63/publications/toplas21/toplas21.pdf#page=8
Total-operation specialization of an effect quantale (binary join semilattice,
monoid, two distributive laws). Prove sequencing monotone in both arguments.
-/
namespace LeanMathProofs.Range0151_0200.N0165
structure EQ (α : Type) where
  join : α → α → α
  seq : α → α → α
  unit : α
  jAssoc : ∀ x y z, join (join x y) z = join x (join y z)
  jComm : ∀ x y, join x y = join y x
  jIdem : ∀ x, join x x = x
  sAssoc : ∀ x y z, seq (seq x y) z = seq x (seq y z)
  sLeft : ∀ x, seq unit x = x
  sRight : ∀ x, seq x unit = x
  dLeft : ∀ x y z, seq x (join y z) = join (seq x y) (seq x z)
  dRight : ∀ x y z, seq (join x y) z = join (seq x z) (seq y z)
def le {α} (Q : EQ α) (x y : α) := Q.join x y = y
theorem trans {α} (Q : EQ α) (x y z : α) (hxy : le Q x y) (hyz : le Q y z) : le Q x z := by
  unfold le at *
  rw [← hyz,← Q.jAssoc,hxy,hyz]
theorem seqMono {α} (Q : EQ α) (a b c d : α) (hab : le Q a b) (hcd : le Q c d) :
    le Q (Q.seq a c) (Q.seq b d) := by
  apply trans Q _ (Q.seq b c) _
  · unfold le at *
    rw [← Q.dRight,hab]
  · unfold le at *
    rw [← Q.dLeft,hcd]
def witness : EQ Bool where
  join := Bool.or
  seq := Bool.and
  unit := true
  jAssoc := by decide
  jComm := by decide
  jIdem := by decide
  sAssoc := by decide
  sLeft := by decide
  sRight := by decide
  dLeft := by decide
  dRight := by decide
#print axioms trans
#print axioms seqMono
#print axioms witness
end LeanMathProofs.Range0151_0200.N0165
