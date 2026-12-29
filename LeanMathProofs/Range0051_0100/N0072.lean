import Lean
set_option autoImplicit false
/-!
# Spohn negative ranking functions (finite version)
Source: https://fitelson.org/few/few_08/spohn_slides.pdf#page=7
On a finite possibility space the finite-disjunction minimum law, empty
rank infinity, and full rank zero are assumptions. Derive monotonicity
under reverse inclusion and the law of negation (one event has rank 0).
-/
namespace LeanMathProofs.Range0051_0100.N0072
inductive Rank where
  | finite : Nat → Rank
  | infinity
  deriving DecidableEq

def rmin : Rank → Rank → Rank
  | .infinity,b => b
  | a,.infinity => a
  | .finite a,.finite b => .finite (min a b)

def Union {α : Type} (A B : α → Prop) : α → Prop := fun x => A x ∨ B x
def Complement {α : Type} (A : α → Prop) : α → Prop := fun x => ¬ A x
def Sub {α : Type} (A B : α → Prop) := ∀ x, A x → B x

structure Ranking (α : Type) where
  ground : List α
  exhaustive : ∀ x, x ∈ ground
  k : (α → Prop) → Rank
  empty : k (fun _ => False) = .infinity
  full : k (fun _ => True) = .finite 0
  disjunction : ∀ A B, k (Union A B) = rmin (k A) (k B)

theorem reverse_inclusion {α : Type} (R : Ranking α) (A B : α → Prop)
    (hs : Sub A B) : rmin (R.k A) (R.k B) = R.k B := by
  have hu : Union A B = B := by
    funext x
    apply propext
    exact ⟨fun h => h.elim (hs x) id, Or.inr⟩
  rw [← R.disjunction, hu]

theorem min_zero (a b : Rank) (h : rmin a b = .finite 0) :
    a = .finite 0 ∨ b = .finite 0 := by
  cases a with
  | infinity => simp [rmin] at h ⊢; exact h
  | finite a =>
      cases b with
      | infinity => simp [rmin] at h ⊢; exact h
      | finite b =>
          simp [rmin] at h
          simp
          omega

theorem negation {α : Type} (R : Ranking α) (A : α → Prop) :
    R.k A = .finite 0 ∨ R.k (Complement A) = .finite 0 := by
  classical
  have hu : Union A (Complement A) = fun _ => True := by
    funext x; apply propext
    exact ⟨fun _ => True.intro, fun _ => Classical.em (A x)⟩
  have hm := R.disjunction A (Complement A)
  rw [hu, R.full] at hm
  exact min_zero _ _ hm.symm

noncomputable def boolRank (A : Bool → Prop) : Rank := by
  classical
  exact if A false then .finite 0 else if A true then .finite 1 else .infinity

noncomputable def model : Ranking Bool where
  ground := [false,true]
  exhaustive := by intro x; cases x <;> simp
  k := boolRank
  empty := by simp [boolRank]
  full := by simp [boolRank]
  disjunction := by
    classical
    intro A B
    by_cases a0 : A false <;> by_cases b0 : B false <;>
      by_cases a1 : A true <;> by_cases b1 : B true <;>
      simp [boolRank, Union, rmin, a0,b0,a1,b1]

#print axioms reverse_inclusion
#print axioms negation
#print axioms model
end LeanMathProofs.Range0051_0100.N0072
