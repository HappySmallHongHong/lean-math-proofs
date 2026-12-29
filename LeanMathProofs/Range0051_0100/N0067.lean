import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false
/-!
# Matthews partial metric
Source: https://www.mdpi.com/2227-7390/12/24/3991 (Section 2)
Nonnegative partial distances may have positive self-distance. Four
partial metric conditions are assumed. Prove the induced metric
d(x,y)=2p(x,y)−p(x,x)−p(y,y) satisfies all usual metric laws.
-/
namespace LeanMathProofs.Range0051_0100.N0067
structure Partial (α : Type) where
  witness : α
  p : α → α → ℝ
  nonnegative : ∀ x y, 0 ≤ p x y
  self_le : ∀ x y, p x x ≤ p x y
  symmetry : ∀ x y, p x y = p y x
  separation : ∀ x y, (p x x = p x y ∧ p x y = p y y) ↔ x = y
  triangle : ∀ x y z, p x z + p y y ≤ p x y + p y z

noncomputable def induced {α : Type} (P : Partial α) (x y : α) : ℝ :=
  2*P.p x y-P.p x x-P.p y y

theorem induced_nonnegative {α : Type} (P : Partial α) (x y : α) :
    0 ≤ induced P x y := by
  have h1 := P.self_le x y
  have h2 := P.self_le y x
  rw [P.symmetry y x] at h2
  unfold induced
  linarith

theorem induced_symmetry {α : Type} (P : Partial α) (x y : α) :
    induced P x y = induced P y x := by
  unfold induced
  rw [P.symmetry x y]
  linarith

theorem induced_separation {α : Type} (P : Partial α) (x y : α) :
    induced P x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 := P.self_le x y
    have h2 := P.self_le y x
    rw [P.symmetry y x] at h2
    unfold induced at h
    apply (P.separation x y).1
    constructor <;> linarith
  · intro h
    rw [h]
    unfold induced
    linarith

theorem induced_triangle {α : Type} (P : Partial α) (x y z : α) :
    induced P x z ≤ induced P x y + induced P y z := by
  have h := P.triangle x y z
  unfold induced
  linarith

noncomputable def boolp (x y : Bool) : ℝ := if x = false ∧ y = false then 0 else 1

noncomputable def model : Partial Bool where
  witness := false
  p := boolp
  nonnegative := by intro x y; cases x <;> cases y <;> norm_num [boolp]
  self_le := by intro x y; cases x <;> cases y <;> norm_num [boolp]
  symmetry := by intro x y; cases x <;> cases y <;> rfl
  separation := by intro x y; cases x <;> cases y <;> norm_num [boolp]
  triangle := by intro x y z; cases x <;> cases y <;> cases z <;> norm_num [boolp]

theorem positive_self_distance : model.p true true = 1 := rfl

#print axioms induced_nonnegative
#print axioms induced_symmetry
#print axioms induced_separation
#print axioms induced_triangle
#print axioms model
#print axioms positive_self_distance
end LeanMathProofs.Range0051_0100.N0067
