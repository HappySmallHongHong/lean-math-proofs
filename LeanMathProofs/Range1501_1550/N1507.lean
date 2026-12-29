import Mathlib

/-! Baltushkin, Ernst & Sieben, First Isomorphism theorem (Theorem 4.1).
Source: https://www.dmlett.com/archive/v16/DML25_v16_pp59-66.pdf#page=4
Actual set-valued options and the quotient graph on kernel classes. -/
namespace LeanMathProofs.Range1501_1550.N1507
def preserving {A B : Type*} (o : A → Set A) (p : B → Set B) (f : A → B) :=
  ∀ x, p (f x) = f '' o x

def quotientOptions {A B : Type*} (o : A → Set A) (p : B → Set B) (f : A → B)
    (h : preserving o p f) : Quotient (Setoid.ker f) → Set (Quotient (Setoid.ker f)) :=
  Quotient.lift (fun x => Quotient.mk (Setoid.ker f) '' o x) (by
    intro x y hxy
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      have he : f a ∈ p (f x) := by rw [h x]; exact ⟨a,ha,rfl⟩
      have he' : f a ∈ p (f y) := by rw [← hxy]; exact he
      rw [h y] at he'
      obtain ⟨b,hb,hba⟩ := he'
      exact ⟨b,hb,Quotient.sound hba⟩
    · rintro ⟨a,ha,rfl⟩
      have he : f a ∈ p (f y) := by rw [h y]; exact ⟨a,ha,rfl⟩
      have he' : f a ∈ p (f x) := by rw [hxy]; exact he
      rw [h x] at he'
      obtain ⟨b,hb,hba⟩ := he'
      exact ⟨b,hb,Quotient.sound hba⟩)

def quotientMap {A B : Type*} (f : A → B) : Quotient (Setoid.ker f) → B :=
  Quotient.lift f (by intro a b h; exact h)

theorem quotient_image_iso {A B : Type*} (o : A → Set A) (p : B → Set B) (f : A → B)
    (h : preserving o p f) :
    Function.Injective (quotientMap f) ∧ Set.range (quotientMap f) = Set.range f ∧
      preserving (quotientOptions o p f h) p (quotientMap f) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
        intro eq
        exact Quotient.sound eq
  constructor
  · ext z
    constructor
    · rintro ⟨q,rfl⟩
      induction q using Quotient.inductionOn with | h a =>
        exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨Quotient.mk _ a,rfl⟩
  · intro x
    induction x using Quotient.inductionOn with | h a =>
      change p (f a) = quotientMap f '' (Quotient.mk (Setoid.ker f) '' o a)
      rw [h a,Set.image_image]
      rfl

#print axioms quotientOptions
#print axioms quotient_image_iso
end LeanMathProofs.Range1501_1550.N1507
