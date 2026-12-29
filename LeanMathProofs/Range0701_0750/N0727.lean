import Mathlib.Data.Set.Lattice
import Mathlib.Data.Nat.Basic
/-! On Rational Choice and the Representation of Decision Problems,
Games 12(4)86 (2021), Axioms15–16, Example18.
https://www.mdpi.com/2073-4336/12/4/86
Binary tree representation of alternatives. IND: the root chooses the
result of one subproblem; EXT: same underlying set entails same outcome.
We prove rationalizing pairwise preference transitive by three bracketings.
-/
namespace LeanMathProofs.Range0701_0750.N0727
inductive Tree (X : Type*) where
  | leaf (x : X)
  | node (a b : Tree X)

def vals {X : Type*} : Tree X → Set X
  | .leaf x => {x}
  | .node a b => vals a ∪ vals b

structure Procedure (X : Type*) where
  choose : Tree X → X
  leaf : ∀ x, choose (.leaf x) = x
  inductiveLaw : ∀ a b, choose (.node a b) = choose a ∨ choose (.node a b) = choose b
  extensional : ∀ a b, vals a = vals b → choose a = choose b

variable {X : Type*}
def pair (a b : X) : Tree X := .node (.leaf a) (.leaf b)
def pref (P : Procedure X) (a b : X) : Prop := P.choose (pair a b) = a

theorem pairChoice (P : Procedure X) (a b : X) :
    P.choose (pair a b) = a ∨ P.choose (pair a b) = b := by
  simpa [pair,P.leaf] using P.inductiveLaw (.leaf a) (.leaf b)

theorem prefTotal (P : Procedure X) (x y : X) : pref P x y ∨ pref P y x := by
  rcases pairChoice P x y with h|h
  · exact Or.inl h
  · right
    unfold pref
    rw [P.extensional (pair y x) (pair x y) (by simp [pair,vals,Set.union_comm]),h]

theorem transitive (P : Procedure X) (x y z : X)
    (hxy : pref P x y) (hyz : pref P y z) : pref P x z := by
  by_cases e1 : x = y
  · simpa [e1] using hyz
  by_cases e2 : y = z
  · simpa [← e2] using hxy
  by_cases e3 : x = z
  · subst z
    rcases pairChoice P x x with h|h <;> exact h
  unfold pref at hxy hyz ⊢
  by_contra hn
  have hz : P.choose (pair x z) = z := (pairChoice P x z).resolve_left hn
  let a := Tree.node (pair x y) (.leaf z)
  let b := Tree.node (.leaf x) (pair y z)
  let c := Tree.node (pair x z) (.leaf y)
  have eab : P.choose a = P.choose b := P.extensional _ _ (by simp [a,b,pair,vals,Set.union_assoc])
  have eac : P.choose a = P.choose c := P.extensional _ _ (by ext u; simp [a,c,pair,vals,or_assoc,or_left_comm,or_comm])
  have ha : P.choose a = x ∨ P.choose a = z := by
    simpa [a,hxy,P.leaf,pref] using P.inductiveLaw (pair x y) (.leaf z)
  have hb : P.choose a = x ∨ P.choose a = y := by
    rw [eab]
    simpa [b,hyz,P.leaf,pref] using P.inductiveLaw (.leaf x) (pair y z)
  have hc : P.choose a = z ∨ P.choose a = y := by
    rw [eac]
    simpa [c,hz,P.leaf] using P.inductiveLaw (pair x z) (.leaf y)
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
    first | exact e1 (ha.symm.trans hc) | exact e1 (ha.symm.trans hb) |
      exact e2 (hb.symm.trans ha) | exact e3 (ha.symm.trans hc) |
      exact e3 (hb.symm.trans ha)

def maxChoose : Tree ℕ → ℕ
  | .leaf x => x
  | .node a b => max (maxChoose a) (maxChoose b)

theorem maxIn (a : Tree ℕ) : maxChoose a ∈ vals a := by
  induction a with
  | leaf x => exact rfl
  | node a b ha hb =>
    rcases le_total (maxChoose a) (maxChoose b) with h|h
    · simp [maxChoose,vals,max_eq_right h,hb]
    · simp [maxChoose,vals,max_eq_left h,ha]

theorem maxBound (a : Tree ℕ) (x : ℕ) (hx : x ∈ vals a) : x ≤ maxChoose a := by
  induction a with
  | leaf y => exact le_of_eq hx
  | node a b ha hb =>
    rcases hx with hx|hx
    · exact le_trans (ha hx) (le_max_left _ _)
    · exact le_trans (hb hx) (le_max_right _ _)

def model : Procedure ℕ where
  choose := maxChoose
  leaf := fun _ => rfl
  inductiveLaw := by
    intro a b
    rcases le_total (maxChoose a) (maxChoose b) with h|h
    · right; exact max_eq_right h
    · left; exact max_eq_left h
  extensional := by
    intro a b h
    exact le_antisymm (maxBound b _ (h ▸ maxIn a)) (maxBound a _ (h.symm ▸ maxIn b))

theorem concrete : model.choose (.node (pair 1 7) (.leaf 4)) = 7 := by decide
#print axioms prefTotal
#print axioms transitive
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0701_0750.N0727
