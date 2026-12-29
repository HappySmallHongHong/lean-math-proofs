import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
/-! Păun linear splicing systems, Definition4 of Existence of constants
in regular splicing languages, Information and Computation (2015),
https://pmc.ncbi.nlm.nih.gov/articles/PMC4866503/ .
Finite initial word set and finite quadruple rules. Generated language is
the least set containing initials and closed under formal cut-and-paste
on words over an arbitrary finite alphabet. Pure formal language model.
-/
namespace LeanMathProofs.Range0701_0750.N0733
structure Rule (X : Type*) where
  u1 : List X
  u2 : List X
  u3 : List X
  u4 : List X
deriving DecidableEq

structure System (X : Type*) [DecidableEq X] [Fintype X] where
  initial : Finset (List X)
  rules : Finset (Rule X)

variable {X : Type*} [DecidableEq X] [Fintype X]

inductive Generated (S : System X) : List X → Prop
  | initial {w : List X} : w ∈ S.initial → Generated S w
  | splice (r : Rule X) (hr : r ∈ S.rules) (a b c d : List X) :
      Generated S (a ++ r.u1 ++ r.u2 ++ b) →
      Generated S (c ++ r.u3 ++ r.u4 ++ d) →
      Generated S (a ++ r.u1 ++ r.u4 ++ d)

def closed (S : System X) (L : Set (List X)) : Prop :=
  ∀ r ∈ S.rules, ∀ a b c d : List X,
    a ++ r.u1 ++ r.u2 ++ b ∈ L → c ++ r.u3 ++ r.u4 ++ d ∈ L →
    a ++ r.u1 ++ r.u4 ++ d ∈ L

theorem leastClosed (S : System X) (L : Set (List X))
    (hInit : ∀ w ∈ S.initial, w ∈ L) (hClosed : closed S L)
    (w : List X) (h : Generated S w) : w ∈ L := by
  induction h with
  | initial hi => exact hInit _ hi
  | splice r hr a b c d _ _ ih1 ih2 => exact hClosed r hr a b c d ih1 ih2

theorem letterInvariant (S : System X) (P : X → Prop)
    (hInit : ∀ w ∈ S.initial, ∀ x ∈ w, P x)
    (w : List X) (h : Generated S w) : ∀ x ∈ w, P x := by
  induction h with
  | initial hi => exact hInit _ hi
  | splice r hr a b c d _ _ ih1 ih2 =>
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((ha|hu1)|hu4)|hd
    · exact ih1 x (by simp [ha])
    · exact ih1 x (by simp [hu1])
    · exact ih2 x (by simp [hu4])
    · exact ih2 x (by simp [hd])

def rule : Rule Bool := ⟨[true],[false],[false],[true]⟩
def model : System Bool := ⟨{[true,false],[false,true]},{rule}⟩

theorem genuinelyNew : Generated model [true,true] ∧ [true,true] ∉ model.initial := by
  constructor
  · exact Generated.splice rule (by decide) [] [] [] []
      (Generated.initial (by decide)) (Generated.initial (by decide))
  · decide
#print axioms leastClosed
#print axioms letterInvariant
#print axioms genuinelyNew
end LeanMathProofs.Range0701_0750.N0733
