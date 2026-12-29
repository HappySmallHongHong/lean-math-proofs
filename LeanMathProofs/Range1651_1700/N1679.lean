import Mathlib
namespace LeanMathProofs.Range1651_1700.N1679
/- Gubanyi, EJGTA 14(1), Lemma 2.1: reattach a tree leaf to
previously isolated root by replacing its unique edge. Explicit
ambient relation, bijective swap is an isomorphism. -/
variable {V : Type*} [DecidableEq V]
def reattached (R : V → V → Prop) (x r y u v : V) : Prop :=
  (R u v ∧ u ≠ x ∧ v ≠ x) ∨ (u=r ∧ v=y) ∨ (u=y ∧ v=r)

theorem leaf_swap_iso (R : V → V → Prop) (x r y : V)
    (hxr : x≠r) (hxy : x≠y) (hry : r≠y)
    (hleft : ∀ z, R x z ↔ z=y) (hright : ∀ z, R z x ↔ z=y)
    (hroot1 : ∀ z, ¬ R r z) (hroot2 : ∀ z, ¬ R z r) (u v : V) :
    reattached R x r y ((Equiv.swap x r) u) ((Equiv.swap x r) v) ↔ R u v := by
  by_cases hu : u=x
  · subst u
    by_cases hv : v=x
    · subst v
      simp [reattached,hxr,hxy,hry,hleft,hroot1]
    by_cases hv2 : v=r
    · subst v
      simp [reattached,hxr,hxy,hry,hleft,hroot2]
    · simp [reattached,Equiv.swap_apply_of_ne_of_ne hv hv2,hxr,hroot1,hleft,hry]
  by_cases hu2 : u=r
  · subst u
    by_cases hv : v=x
    · subst v
      simp [reattached,hxr,hxy,hry,hroot1]
    by_cases hv2 : v=r
    · subst v
      simp [reattached,hxr,hxy,hry,hroot1]
    · simp [reattached,Equiv.swap_apply_of_ne_of_ne hv hv2,hxr,hxy,hroot1]
  by_cases hv : v=x
  · subst v
    simp [reattached,Equiv.swap_apply_of_ne_of_ne hu hu2,hxr,hry,hroot2,hright]
  by_cases hv2 : v=r
  · subst v
    simp [reattached,Equiv.swap_apply_of_ne_of_ne hu hu2,hxr,hxy,hroot2]
  · simp [reattached,Equiv.swap_apply_of_ne_of_ne hu hu2,
      Equiv.swap_apply_of_ne_of_ne hv hv2,hu,hu2,hv,hv2]

#print axioms leaf_swap_iso
end LeanMathProofs.Range1651_1700.N1679
