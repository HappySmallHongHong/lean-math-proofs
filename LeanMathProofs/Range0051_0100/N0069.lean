import Lean
set_option autoImplicit false
/-!
# Pretrees with closed interval axioms
Source: https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/limit-pretrees-for-free-group-automorphisms-existence/C911BA09AFF8607A85A3BE47F2E8BEF6 (section 2.2, appendix B)
Symmetric endpoints, thinness and linearity are assumed. They entail
the subinterval lemma and the singleton-overlap property for intervals
split at a middle point. Integer intervals provide a model.
-/
namespace LeanMathProofs.Range0051_0100.N0069
structure Pretree (α : Type) where
  witness : α
  interval : α → α → α → Prop
  symm : ∀ p q z, interval p q z ↔ interval q p z
  ends : ∀ p q, interval p q p ∧ interval p q q
  thin : ∀ p q r z, interval p r z → interval p q z ∨ interval q r z
  linear : ∀ p q r, interval p q r → interval p r q → q = r

theorem subinterval {α : Type} (T : Pretree α) (p q r s : α)
    (hq : T.interval p r q) (hs : T.interval p q s) : T.interval p r s := by
  rcases T.thin p r q s hs with h | h
  · exact h
  · rcases T.thin p s r q hq with h1 | h1
    · have he := T.linear p q s hs h1
      rwa [← he]
    · have he := T.linear r q s h ((T.symm s r q).1 h1)
      rwa [← he]

theorem split_overlap {α : Type} (T : Pretree α) (p q r s : α)
    (hq : T.interval p r q) (hs1 : T.interval p q s)
    (hs2 : T.interval q r s) : s = q := by
  rcases T.thin p s r q hq with h | h
  · exact (T.linear p q s hs1 h).symm
  · exact (T.linear r q s ((T.symm q r s).1 hs2) ((T.symm s r q).1 h)).symm

def integerModel : Pretree Int where
  witness := 0
  interval := fun p q z => (p ≤ z ∧ z ≤ q) ∨ (q ≤ z ∧ z ≤ p)
  symm := by intro p q z; omega
  ends := by intro p q; omega
  thin := by intro p q r z h; omega
  linear := by intro p q r h1 h2; omega

#print axioms subinterval
#print axioms split_overlap
#print axioms integerModel
end LeanMathProofs.Range0051_0100.N0069
