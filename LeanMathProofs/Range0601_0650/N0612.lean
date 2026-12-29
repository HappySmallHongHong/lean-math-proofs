import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
/-! Binary basic-signature Płonka partition operation, Bergman & Failing (2015)
Thm 3.3 (P1–P5), https://www.davidfailing.com/publication/2015-algebra-universalis/2015-algebra-universalis.pdf#page=8
For one additional binary operation, the fiber equivalence is a congruence.
-/
namespace LeanMathProofs.Range0601_0650.N0612
structure Partition (A : Type*) where
  inhabited : Nonempty A
  p : A → A → A
  f : A → A → A
  idem : ∀ x, p x x = x
  assoc : ∀ x y z, p (p x y) z = p x (p y z)
  commuteTail : ∀ x y z, p x (p y z) = p x (p z y)
  distributeIn : ∀ x y z, p x (f y z) = p (p x y) z
  distributeOut : ∀ x y z, p (f x y) z = f (p x z) (p y z)

def fiber (P : Partition A) (x y : A) : Prop := P.p x y = x ∧ P.p y x = y

theorem fiberEquivalence (P : Partition A) : Equivalence (fiber P) where
  refl x := ⟨P.idem x, P.idem x⟩
  symm h := ⟨h.2,h.1⟩
  trans := by
    intro a b c hab hbc
    refine ⟨?_, ?_⟩
    · calc
        P.p a c = P.p (P.p a b) c := by rw [hab.1]
        _ = P.p a (P.p b c) := P.assoc _ _ _
        _ = a := by rw [hbc.1,hab.1]
    · calc
        P.p c a = P.p (P.p c b) a := by rw [hbc.2]
        _ = P.p c (P.p b a) := P.assoc _ _ _
        _ = c := by rw [hab.2,hbc.2]

theorem fiberClosure (P : Partition A) {a b c : A} (ha : fiber P a c) (hb : fiber P b c) :
    fiber P (P.f a b) c := by
  refine ⟨?_, ?_⟩
  · rw [P.distributeOut, ha.1,hb.1]
  · rw [P.distributeIn,ha.2,hb.2]

def pOp (x y : Bool × Bool) := (x.1 || y.1, x.2)
def fOp (x y : Bool × Bool) := (x.1 || y.1, x.2 && y.2)
def model : Partition (Bool × Bool) where
  inhabited := ⟨(false,false)⟩
  p := pOp
  f := fOp
  idem := by decide
  assoc := by decide
  commuteTail := by decide
  distributeIn := by decide
  distributeOut := by decide

theorem nontrivialFibers : fiber model (false,true) (false,false) ∧
    ¬ fiber model (false,true) (true,true) := by unfold fiber; decide
#print axioms fiberEquivalence
#print axioms fiberClosure
#print axioms model
#print axioms nontrivialFibers
end LeanMathProofs.Range0601_0650.N0612
