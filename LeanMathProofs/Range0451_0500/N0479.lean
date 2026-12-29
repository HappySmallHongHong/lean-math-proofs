import Lean
/-! Suppes, Finite equal-interval measurement structures, Definition 5
https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/finite_equal-interval_measurement_structures_118.pdf#page=7 .
Finite nonempty carrier, comparison of signed differences. J is the
immediate-predecessor relation, not extra primitive. -/
namespace LeanMathProofs.Range0451_0500.N0479
abbrev eqd {A : Type} (R : A→A→A→A→Prop) (a b c d : A) := R a b c d ∧ R c d a b
abbrev above {A : Type} (R : A→A→A→A→Prop) (a b : A) := ¬ R a a a b
abbrev indifferent {A : Type} (R : A→A→A→A→Prop) (a b : A) := eqd R a b b a
abbrev adj {A : Type} (R : A→A→A→A→Prop) (a b : A) :=
  above R a b ∧ ∀ c, above R a c→indifferent R b c ∨ above R b c
structure DS (A : Type) where
  inh : Nonempty A
  finite : ∃ l : List A, ∀ x, x∈l
  R : A→A→A→A→Prop
  total : ∀ a b c d, R a b c d ∨ R c d a b
  trans : ∀ a b c d e f, R a b c d→R c d e f→R a b e f
  cross : ∀ a b c d, R a b c d→R a c b d
  reverse : ∀ a b c d, R a b c d→R d c b a
  spacing : ∀ a b c d, adj R a b→adj R c d→eqd R a b c d
variable {A : Type} (D : DS A)
theorem crossIff (a b c d : A) : D.R a b c d ↔ D.R a c b d :=
  ⟨D.cross a b c d,D.cross a c b d⟩
theorem diagonal (a b : A) : eqd D.R a a b b := by
  have h : D.R a b a b := by rcases D.total a b a b with h|h <;> exact h
  have h1 := D.cross a b a b h
  exact ⟨h1,D.reverse a a b b h1⟩
abbrev rel (a b c d : Fin 3) := (a.val : Int)-b.val≥(c.val : Int)-d.val
def model : DS (Fin 3) where
  inh := ⟨0⟩
  finite := by refine ⟨[0,1,2],?_⟩; decide
  R := rel
  total := by decide
  trans := by decide
  cross := by decide
  reverse := by decide
  spacing := by decide
#print axioms crossIff
#print axioms diagonal
#print axioms model
end LeanMathProofs.Range0451_0500.N0479
