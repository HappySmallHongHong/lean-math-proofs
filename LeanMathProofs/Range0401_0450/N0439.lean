import Mathlib.Data.Finset.Basic
/-! Scott information systems (finite consistent neighborhoods and entailment),
https://www.math.unipd.it/~basilio/4WFTop-revised.pdf#page=2 .
We use a token carrier with decidable equality (countable for Scott's
effective presentation); consistency and entailment obey the five rules.
Derive weakening and propagation to finite unions of entailed tokens.
-/
namespace LeanMathProofs.Range0401_0450.N0439
open Finset
structure SIS (T : Type) [DecidableEq T] where
  nonempty : Nonempty T
  Con : Finset T→Prop
  entails : Finset T→T→Prop
  singleton : ∀ a, Con {a}
  downward : ∀ a b, Con b → a⊆b → Con a
  propagate : ∀ a b, Con a → entails a b → Con (insert b a)
  member : ∀ a b, Con a → b∈a → entails a b
  cut : ∀ a b c, Con a → Con b → (∀ x∈b, entails a x) → entails b c → entails a c

variable {T : Type} [DecidableEq T] (S : SIS T)
theorem weakening (a b : Finset T) (x : T) (ha : S.Con a) (hb : S.Con b)
    (h : a⊆b) (he : S.entails a x) : S.entails b x :=
  S.cut b a x hb ha (fun y hy => S.member b y hb (h hy)) he

theorem finitePropagation (a b : Finset T) (ha : S.Con a)
    (h : ∀ x∈b, S.entails a x) : S.Con (a∪b) := by
  induction b using Finset.induction_on with
  | empty => simpa
  | @insert x b hx ih =>
    have hb : ∀ y∈b,S.entails a y := fun y hy => h y (mem_insert_of_mem hy)
    have hc := ih hb
    have hx' : S.entails (a∪b) x := weakening S a (a∪b) x ha hc
      Finset.subset_union_left (h x (mem_insert_self _ _))
    have e : a∪insert x b=insert x (a∪b) := by ext y; simp [or_assoc,or_left_comm]
    rw [e]
    exact S.propagate _ _ hc hx'

def model : SIS Bool where
  nonempty := ⟨true⟩
  Con := fun _ => True
  entails := fun a x => x∈a
  singleton := by intros; trivial
  downward := by intros; trivial
  propagate := by intros; trivial
  member := by intro a b _ h; exact h
  cut := by intro a b c _ _ h hc; exact h c hc

#print axioms weakening
#print axioms finitePropagation
#print axioms model
end LeanMathProofs.Range0401_0450.N0439
