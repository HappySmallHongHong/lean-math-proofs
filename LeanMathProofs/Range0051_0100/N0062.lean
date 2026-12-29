import Lean
set_option autoImplicit false
/-!
# Fishburn interval order axioms
Source: https://www.sciencedirect.com/science/article/pii/0022249670900623
Irreflexivity and the interval order cross axiom imply transitivity and
asymmetry; predecessor sets are linearly ordered by inclusion. The latter
uses the cross axiom to rule out incomparable predecessor sets.
-/
namespace LeanMathProofs.Range0051_0100.N0062
structure IntervalOrder (α : Type) where
  lt : α → α → Prop
  irrefl : ∀ a, ¬ lt a a
  crossing : ∀ a b c d, lt a b → lt c d → lt a d ∨ lt c b

theorem trans {α : Type} (O : IntervalOrder α) (a b c : α)
    (h1 : O.lt a b) (h2 : O.lt b c) : O.lt a c := by
  rcases O.crossing a b b c h1 h2 with h | h
  · exact h
  · exact False.elim (O.irrefl b h)

theorem asymm {α : Type} (O : IntervalOrder α) (a b : α) (h : O.lt a b) : ¬ O.lt b a :=
  fun h' => O.irrefl a (trans O a b a h h')

theorem predecessors_nested {α : Type} (O : IntervalOrder α) (a b : α) :
    (∀ x, O.lt x a → O.lt x b) ∨ (∀ x, O.lt x b → O.lt x a) := by
  classical
  by_cases h : ∀ x, O.lt x a → O.lt x b
  · exact Or.inl h
  · apply Or.inr
    intro y hy
    apply Classical.byContradiction
    intro hn
    apply h
    intro x hx
    rcases O.crossing x a y b hx hy with hb | ha
    · exact hb
    · exact False.elim (hn ha)

def integerModel : IntervalOrder Int where
  lt := fun x y => x+1 < y
  irrefl := by intro a; omega
  crossing := by intro a b c d h1 h2; omega

#print axioms trans
#print axioms asymm
#print axioms predecessors_nested
#print axioms integerModel
end LeanMathProofs.Range0051_0100.N0062
