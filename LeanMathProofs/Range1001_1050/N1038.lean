import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Basic
/-! Woeginger, A symmetry axiom for scientific impact indices,
DOI 10.1016/j.joi.2008.09.001, Theorem 4.3 and §6.
Ferrers diagrams contained in a 2-by-2 square (six partitions), treating
trailing zeros as irrelevant. Restricted A2, S, C and monotonicity. -/
namespace LeanMathProofs.Range1001_1050.N1038
inductive Diagram | empty | one | row | column | hook | square
  deriving DecidableEq

open Diagram

def first : Diagram → ℕ
  | empty => 0 | one => 1 | row => 2 | column => 1 | hook => 2 | square => 2

def second : Diagram → ℕ
  | empty => 0 | one => 0 | row => 0 | column => 1 | hook => 1 | square => 2

def transpose : Diagram → Diagram
  | row => column | column => row | d => d

abbrev leD (x y : Diagram) : Prop := first x ≤ first y ∧ second x ≤ second y

abbrev addArticle (x y : Diagram) (c : ℕ) : Prop :=
  (second x=0 ∧ first y=max (first x) c ∧ second y=min (first x) c)

structure Index where
  f : Diagram → ℕ
  zero : f empty=0
  mono : ∀ x y, leD x y → f x ≤ f y
  symmetry : ∀ x, f (transpose x)=f x
  a2 : ∀ x y, addArticle x y (f x+1) → f x < f y
  c : ∀ x y, leD x y → first y ≤ first x+1 → second y ≤ second x+1 →
    f y ≤ f x+1

def score : Diagram → ℕ
  | empty => 0 | one | row | column => 1 | hook | square => 2

theorem unique (I : Index) (d : Diagram) : I.f d=score d := by
  have hzero := I.zero
  have h1 := I.a2 empty one (by simp [I.zero,addArticle,first,second])
  have h2 := I.c empty one (by decide) (by decide) (by decide)
  have e1 : I.f one=1 := by omega
  have h3 := I.c empty column (by decide) (by decide) (by decide)
  have h4 := I.mono one column (by decide)
  have e2 : I.f column=1 := by omega
  have e3 : I.f row=1 := by simpa [transpose] using (I.symmetry row).symm.trans e2
  have h5 := I.a2 one hook (by simp [e1,addArticle,first,second])
  have h6 := I.mono hook square (by decide)
  have h7 := I.c column square (by decide) (by decide) (by decide)
  have e4 : I.f hook=2 := by omega
  have e5 : I.f square=2 := by omega
  cases d <;> simp [score,I.zero,e1,e2,e3,e4,e5]

def model : Index where
  f := score
  zero := rfl
  mono x y := by cases x <;> cases y <;> decide
  symmetry x := by cases x <;> decide
  a2 x y := by cases x <;> cases y <;> decide
  c x y := by cases x <;> cases y <;> decide

theorem modelHook : model.f hook=2 := rfl
#print axioms unique
#print axioms model
#print axioms modelHook
end LeanMathProofs.Range1001_1050.N1038
