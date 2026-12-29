import Mathlib.Data.Fintype.Basic
/-! Bang-Jensen, "Locally semicomplete digraphs: A generalization of
tournaments" (1990), DOI 10.1002/jgt.3190140310.
Loopless directed graph with both incoming and outgoing neighborhoods
semicomplete. Derive a claw-free underlying graph, and a proper model. -/
namespace LeanMathProofs.Range0901_0950.N0926
def joined {V : Type*} (A : V→V→Prop) (x y : V) : Prop := A x y ∨ A y x
structure IsLocal {V : Type*} (A : V→V→Prop) : Prop where
  loopless : ∀ x, ¬ A x x
  in_local : ∀ x a b, a≠b → A a x → A b x → joined A a b
  out_local : ∀ x a b, a≠b → A x a → A x b → joined A a b

theorem claw_free {V : Type*} {A : V→V→Prop} (h : IsLocal A)
    (x a b c : V) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : joined A x a) (hb : joined A x b) (hc : joined A x c) :
    joined A a b ∨ joined A a c ∨ joined A b c := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
  · exact Or.inl (h.out_local x a b hab ha hb)
  · exact Or.inl (h.out_local x a b hab ha hb)
  · exact Or.inr (Or.inl (h.out_local x a c hac ha hc))
  · exact Or.inr (Or.inr (h.in_local x b c hbc hb hc))
  · exact Or.inr (Or.inr (h.out_local x b c hbc hb hc))
  · exact Or.inr (Or.inl (h.in_local x a c hac ha hc))
  · exact Or.inl (h.in_local x a b hab ha hb)
  · exact Or.inl (h.in_local x a b hab ha hb)
theorem reverse {V : Type*} {A : V→V→Prop} (h : IsLocal A) :
    IsLocal (fun x y => A y x) where
  loopless := h.loopless
  in_local := by intro x a b hne ha hb; exact (h.out_local x a b hne ha hb).symm
  out_local := by intro x a b hne ha hb; exact (h.in_local x a b hne ha hb).symm

def cycle (x y : Fin 4) : Prop := y.val=(x.val+1)%4
instance : DecidableRel cycle := fun x y => inferInstanceAs (Decidable (y.val=(x.val+1)%4))
instance (x y : Fin 4) : Decidable (joined cycle x y) := inferInstanceAs (Decidable (cycle x y ∨ cycle y x))
theorem cycle_model : IsLocal cycle where
  loopless := by decide
  in_local := by decide
  out_local := by decide
theorem not_semicomplete : ¬ joined cycle 0 2 := by decide
theorem not_quasitransitive : cycle 0 1 ∧ cycle 1 2 ∧ ¬ joined cycle 0 2 := by decide
#print axioms claw_free
#print axioms reverse
#print axioms cycle_model
#print axioms not_semicomplete
#print axioms not_quasitransitive
end LeanMathProofs.Range0901_0950.N0926
