import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
/-! Minkowski plane in two parallel coordinates ("semi-classical 2-dimensional
Minkowski planes", 2024, §1): https://doi.org/10.1007/s00010-024-01056-2
Coordinates encode the unique crossing of the two parallel classes.
Richness, unique parallel projection, triple-joining and tangency axioms.
-/
namespace LeanMathProofs.Range0601_0650.N0607
def unique {A : Type*} (P : A → Prop) := ∃ a, P a ∧ ∀ b, P b → b = a
def nonparallel (p q : X × Y) := p.1 ≠ q.1 ∧ p.2 ≠ q.2
structure MP (X Y C : Type*) where
  on : C → X × Y → Prop
  leftProjection : ∀ c x, unique (fun y => on c (x,y))
  rightProjection : ∀ c y, unique (fun x => on c (x,y))
  join : ∀ p q r, nonparallel p q → nonparallel p r → nonparallel q r →
    unique (fun c => on c p ∧ on c q ∧ on c r)
  tangent : ∀ c p q, on c p → ¬ on c q → nonparallel p q →
    unique (fun d => on d q ∧ on d p ∧ ∀ r, on c r → on d r → r = p)
  rich : ∃ p q r : X × Y, nonparallel p q ∧ nonparallel p r ∧ nonparallel q r

theorem commonThree (M : MP X Y C) {c d : C} {p q r : X × Y}
    (h₁ : nonparallel p q) (h₂ : nonparallel p r) (h₃ : nonparallel q r)
    (hc : M.on c p ∧ M.on c q ∧ M.on c r)
    (hd : M.on d p ∧ M.on d q ∧ M.on d r) : c = d := by
  obtain ⟨e,_,he⟩ := M.join p q r h₁ h₂ h₃
  exact (he c hc).trans (he d hd).symm

def incidence (c : Fin 3 × Bool) (p : Fin 3 × Fin 3) :=
  p.2 = if c.2 then c.1 + p.1 else c.1 - p.1
instance (c : Fin 3 × Bool) (p : Fin 3 × Fin 3) : Decidable (incidence c p) :=
  inferInstanceAs (Decidable (p.2 = if c.2 then c.1 + p.1 else c.1 - p.1))
instance [DecidableEq X] [DecidableEq Y] (p q : X × Y) : Decidable (nonparallel p q) :=
  inferInstanceAs (Decidable (p.1 ≠ q.1 ∧ p.2 ≠ q.2))
instance [Fintype A] [DecidableEq A] (P : A → Prop) [DecidablePred P] : Decidable (unique P) := by
  unfold unique; infer_instance
set_option synthInstance.maxSize 10000 in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 2000 in
def model : MP (Fin 3) (Fin 3) (Fin 3 × Bool) where
  on := incidence
  leftProjection := by decide
  rightProjection := by decide
  join := by decide
  tangent := by decide
  rich := by decide
#print axioms commonThree
#print axioms model
end LeanMathProofs.Range0601_0650.N0607
