import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Bool.Basic
/-! Two-criterion discrete Sugeno functional, characterization via
monotonicity, comonotonic maximum, minimum homogeneity and idempotence (equivalent two-criterion characterization variant):
https://orbilu.uni.lu/bitstream/10993/2837/1/SugenoSurvey.pdf#page=6 .
Work over an arbitrary bounded chain of grades; derive the two-coordinate
indicator representation exactly.
-/
namespace LeanMathProofs.Range0351_0400.N0377
def comono {A : Type} [LinearOrder A] (x y : A × A) : Prop :=
  (x.1 ≤ x.2 ∧ y.1 ≤ y.2) ∨ (x.2 ≤ x.1 ∧ y.2 ≤ y.1)

structure Sugeno (A : Type) [LinearOrder A] [BoundedOrder A] where
  I : A × A → A
  idem : ∀ a, I (a,a)=a
  mono : ∀ x y, x.1≤y.1 → x.2≤y.2 → I x≤I y
  maxLaw : ∀ x y, comono x y → I (max x.1 y.1,max x.2 y.2) = max (I x) (I y)
  minHom : ∀ a x, I (min a x.1,min a x.2) = min a (I x)

variable {A : Type} [LinearOrder A] [BoundedOrder A] (F : Sugeno A)

theorem orderedRepresentation (a b : A) (h : a ≤ b) :
    F.I (a,b) = max a (min b (F.I (⊥,⊤))) := by
  have hc : comono (a,a) (⊥,b) := Or.inl ⟨le_rfl,bot_le⟩
  have hm := F.maxLaw (a,a) (⊥,b) hc
  simp only [max_eq_left bot_le, max_eq_right h, F.idem] at hm
  have hh := F.minHom b (⊥,⊤)
  simp only [min_eq_right bot_le, min_eq_left le_top] at hh
  rw [hh] at hm
  exact hm

theorem reverseRepresentation (a b : A) (h : b ≤ a) :
    F.I (a,b) = max b (min a (F.I (⊤,⊥))) := by
  have hc : comono (b,b) (a,⊥) := Or.inr ⟨le_rfl,bot_le⟩
  have hm := F.maxLaw (b,b) (a,⊥) hc
  simp only [max_eq_left bot_le, max_eq_right h, F.idem] at hm
  have hh := F.minHom a (⊤,⊥)
  simp only [min_eq_right bot_le, min_eq_left le_top] at hh
  rw [hh] at hm
  exact hm

def model : Sugeno Bool where
  I := Prod.fst
  idem := by intro a; rfl
  mono := by intro x y h _; exact h
  maxLaw := by intros; rfl
  minHom := by intros; rfl

#print axioms orderedRepresentation
#print axioms reverseRepresentation
#print axioms model
end LeanMathProofs.Range0351_0400.N0377
