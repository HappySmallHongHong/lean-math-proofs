import Mathlib.Tactic.FinCases

/-! Conditional (short-circuit) C-algebras.
Source: Panicker, Krishna, Bhaduri, "Axiomatization of if-then-else over possibly
non-halting programs and tests", Def. 1.11, Example 1.13:
https://www.iitg.ac.in/pbhaduri/papers/IJAC%202017.pdf#page=5
The seven equations are hypotheses, not global axioms.
-/
namespace LeanMathProofs.Range0551_0600.N0600

structure CA (A : Type*) where
  inhabited : Nonempty A
  neg : A → A
  conj : A → A → A
  disj : A → A → A
  invol : ∀ a, neg (neg a) = a
  demorgan : ∀ a b, neg (conj a b) = disj (neg a) (neg b)
  assoc : ∀ a b c, conj (conj a b) c = conj a (conj b c)
  dist : ∀ a b c, conj a (disj b c) = disj (conj a b) (conj a c)
  short : ∀ a b c, conj (disj a b) c = disj (conj a c) (conj (conj (neg a) b) c)
  absorb : ∀ a b, disj a (conj a b) = a
  commute : ∀ a b, disj (conj a b) (conj b a) = disj (conj b a) (conj a b)

theorem dualDemorgan (C : CA A) (a b : A) :
    C.neg (C.disj a b) = C.conj (C.neg a) (C.neg b) := by
  have h := C.demorgan (C.neg a) (C.neg b)
  rw [C.invol, C.invol] at h
  rw [← h, C.invol]

theorem dualAbsorb (C : CA A) (a b : A) :
    C.conj a (C.disj a b) = a := by
  have h := congrArg C.neg (C.absorb (C.neg a) (C.neg b))
  simp only [dualDemorgan, C.invol, C.demorgan] at h
  exact h

theorem idem (C : CA A) (a : A) :
    C.disj a a = a ∧ C.conj a a = a := by
  have h := C.absorb a (C.disj a a)
  rw [dualAbsorb] at h
  refine ⟨h, ?_⟩
  have q := congrArg C.neg (C.absorb (C.neg a) (C.neg a))
  simp only [dualDemorgan, C.invol, C.demorgan] at q
  rw [h] at q
  exact q

inductive Truth where | t | f | u
deriving DecidableEq
def ng : Truth → Truth | .t => .f | .f => .t | .u => .u
def cj : Truth → Truth → Truth | .t, b => b | .f, _ => .f | .u, _ => .u
def dj : Truth → Truth → Truth | .t, _ => .t | .f, b => b | .u, _ => .u
def model : CA Truth where
  inhabited := ⟨.u⟩
  neg := ng
  conj := cj
  disj := dj
  invol := by intro a; cases a <;> rfl
  demorgan := by intro a b; cases a <;> cases b <;> rfl
  assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  dist := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  short := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  absorb := by intro a b; cases a <;> cases b <;> rfl
  commute := by intro a b; cases a <;> cases b <;> rfl

theorem notCommutative : model.conj .f .u ≠ model.conj .u .f := by decide
#print axioms idem
#print axioms model
#print axioms notCommutative
end LeanMathProofs.Range0551_0600.N0600
