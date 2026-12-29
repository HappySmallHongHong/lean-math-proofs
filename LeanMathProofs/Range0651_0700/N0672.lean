import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Basic
/-! Manzini–Mariotti, Rationalizing Boundedly Rational Choice:
Sequential Rationalizability and Rational Shortlist Methods, IZA DP1239
(2004), https://docs.iza.org/dp1239.pdf (definition of RSM and Theorem 10).
Two successive asymmetric dominance relations, with unique final survivor
for every nonempty menu. Empty menu ignored. We derive expansion (tau)
from the two-stage definition, and exhibit a cyclic pairwise choice model.
-/
namespace LeanMathProofs.Range0651_0700.N0672
def survives {X : Type*} (r : X → X → Prop) (s : Finset X) (x : X) : Prop :=
  x ∈ s ∧ ∀ y ∈ s, ¬ r y x

def final {X : Type*} (r t : X → X → Prop) (s : Finset X) (x : X) : Prop :=
  survives r s x ∧ ∀ y, survives r s y → ¬ t y x
structure RSM (X : Type*) [DecidableEq X] where
  first : X → X → Prop
  second : X → X → Prop
  asym1 : ∀ x y, first x y → ¬ first y x
  asym2 : ∀ x y, second x y → ¬ second y x
  choose : Finset X → X
  chosen : ∀ s, s.Nonempty → final first second s (choose s)
  uniq : ∀ s x y, final first second s x → final first second s y → x = y

variable {X : Type*} [DecidableEq X]
theorem expansion (C : RSM X) (s t : Finset X) (hs : s.Nonempty) (ht : t.Nonempty)
    (h : C.choose s = C.choose t) : C.choose (s ∪ t) = C.choose s := by
  have h1 := C.chosen s hs
  have h2 := C.chosen t ht
  rw [← h] at h2
  have hx : survives C.first (s ∪ t) (C.choose s) := by
    refine ⟨Finset.mem_union_left _ h1.1.1,?_⟩
    intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact h1.1.2 y hy
    · exact h2.1.2 y hy
  have hy : final C.first C.second (s ∪ t) (C.choose s) := by
    refine ⟨hx,?_⟩
    intro y hy
    rcases Finset.mem_union.mp hy.1 with hys|hyt
    · exact h1.2 y ⟨hys,fun z hz => hy.2 z (Finset.mem_union_left _ hz)⟩
    · exact h2.2 y ⟨hyt,fun z hz => hy.2 z (Finset.mem_union_right _ hz)⟩
  apply C.uniq _ _ _ (C.chosen _ _) hy
  obtain ⟨z,hz⟩ := hs
  exact ⟨z,Finset.mem_union_left _ hz⟩

abbrev A := Fin 3
def first (x y : A) : Prop := x = 1 ∧ y = 0
def second (x y : A) : Prop := x = 0 ∧ y = 2 ∨ x = 2 ∧ y = 1
instance (x y : A) : Decidable (first x y) := by unfold first; infer_instance
instance (x y : A) : Decidable (second x y) := by unfold second; infer_instance
instance (s : Finset A) (x : A) : Decidable (survives first s x) := by unfold survives; infer_instance
instance (s : Finset A) (x : A) : Decidable (final first second s x) := by unfold final; infer_instance

def choice (s : Finset A) : A :=
  if 1 ∈ s then (if 2 ∈ s then 2 else 1) else if 0 ∈ s then 0 else 2

def model : RSM A where
  first := first
  second := second
  asym1 := by decide
  asym2 := by decide
  choose := choice
  chosen := by decide
  uniq := by decide

theorem cyclical : model.choose {0,1} = 1 ∧ model.choose {1,2} = 2 ∧
    model.choose {0,2} = 0 := by decide
#print axioms expansion
#print axioms model
#print axioms cyclical
end LeanMathProofs.Range0651_0700.N0672
