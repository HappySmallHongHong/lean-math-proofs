import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
/-! Directed triple system, as in "Smallest defining sets of directed
triple systems" (Discrete Mathematics, 2009).
Every ordered pair occurs in exactly one transitive ordered triple.
Unlike cyclic (Mendelsohn) triples, edges are (a,b),(a,c),(b,c). -/
namespace LeanMathProofs.Range0901_0950.N0941
abbrev Triple (P : Type*) := P×P×P
def distinct {P} (t : Triple P) : Prop :=
  t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2
def covers {P} (t : Triple P) (x y : P) : Prop :=
  (x=t.1 ∧ y=t.2.1) ∨ (x=t.1 ∧ y=t.2.2) ∨ (x=t.2.1 ∧ y=t.2.2)
structure IsDTS {P : Type*} (T : Triple P→Prop) : Prop where
  finite : Finite P
  nonempty : Nonempty P
  proper : ∀ t, T t → distinct t
  pair : ∀ x y, x≠y → ∃! t, T t ∧ covers t x y

theorem no_two_directions {P} (t : Triple P) (hd : distinct t) (x y : P)
    (h : covers t x y) : ¬ covers t y x := by
  rcases t with ⟨a,b,c⟩
  rcases hd with ⟨hab,hac,hbc⟩
  simp only [covers, Prod.fst, Prod.snd] at *
  rintro (⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩) <;>
    rcases h with ⟨h3,h4⟩|⟨h3,h4⟩|⟨h3,h4⟩ <;> subst_vars <;> contradiction

theorem exactly_two_unordered {P} {T : Triple P→Prop} (D : IsDTS T)
    (x y : P) (hn : x≠y) :
    ∃ t u : Triple P, t≠u ∧ T t ∧ T u ∧
      ∀ w, (T w ∧ (covers w x y ∨ covers w y x)) ↔ w=t ∨ w=u := by
  obtain ⟨t,ht,htuniq⟩ := D.pair x y hn
  obtain ⟨u,hu,huuniq⟩ := D.pair y x hn.symm
  have htu : t≠u := by
    intro h
    exact no_two_directions t (D.proper t ht.1) x y ht.2 (h ▸ hu.2)
  refine ⟨t,u,htu,ht.1,hu.1,?_⟩
  intro w
  constructor
  · rintro ⟨hw,h|h⟩
    · exact Or.inl (htuniq w ⟨hw,h⟩)
    · exact Or.inr (huuniq w ⟨hw,h⟩)
  · rintro (rfl|rfl)
    · exact ⟨ht.1,Or.inl ht.2⟩
    · exact ⟨hu.1,Or.inr hu.2⟩

def model (t : Triple (Fin 3)) : Prop := t=(0,1,2) ∨ t=(2,1,0)
instance (t : Triple (Fin 3)) : Decidable (model t) := inferInstanceAs (Decidable (t=(0,1,2) ∨ t=(2,1,0)))
instance (t : Triple (Fin 3)) : Decidable (distinct t) := inferInstanceAs (Decidable (t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2))
instance (t : Triple (Fin 3)) (x y : Fin 3) : Decidable (covers t x y) :=
  inferInstanceAs (Decidable ((x=t.1 ∧ y=t.2.1) ∨ (x=t.1 ∧ y=t.2.2) ∨ (x=t.2.1 ∧ y=t.2.2)))
theorem model_dts : IsDTS model where
  finite := inferInstance
  nonempty := inferInstance
  proper := by decide
  pair := by simp only [ExistsUnique]; decide
#print axioms no_two_directions
#print axioms exactly_two_unordered
#print axioms model_dts
end LeanMathProofs.Range0901_0950.N0941
