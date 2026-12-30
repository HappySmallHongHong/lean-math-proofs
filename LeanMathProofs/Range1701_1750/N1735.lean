import Mathlib
namespace LeanMathProofs.Range1701_1750.N1735
/- Dekhtiar and Kozerenko, JCMCC128 (2026), Proposition3.6. Exact edge-preimage condition and homomorphism imply non-isolated restriction is an adjacency-preserving/reflected bijection. -/
variable {X Y : Type*}
def active (R : X → X → Prop) (x : X) := ∃ y, R x y
def BEP (G : X→X→Prop) (H : Y→Y→Prop) (f : X→Y) :=
  ∀ u v, H u v → ∃ a b, f a=u ∧ f b=v ∧ G a b ∧
  ∀ z, (f z=u ∨ f z=v) → z=a ∨ z=b
theorem active_equiv (G : X→X→Prop) (H : Y→Y→Prop) (f : X→Y)
    (hB : BEP G H f) (hH : ∀ u, ¬H u u)
    (hom : ∀ a b, G a b → H (f a) (f b)) (x : X) :
    active G x ↔ active H (f x) := by
  constructor
  · rintro ⟨y,hy⟩; exact ⟨f y,hom x y hy⟩
  · rintro ⟨v,hv⟩
    rcases hB (f x) v hv with ⟨a,b,ha,hb,hab,hfib⟩
    rcases hfib x (Or.inl rfl) with hx|hx
    · exact ⟨b,hx.symm ▸ hab⟩
    · exfalso
      apply hH (f x)
      have h' : f x=v := by rw [hx,hb]
      rw [← h'] at hv
      exact hv
theorem active_injective (G : X→X→Prop) (H : Y→Y→Prop) (f : X→Y)
    (hB : BEP G H f) (hH : ∀ u, ¬H u u)
    (hom : ∀ a b, G a b → H (f a) (f b))
    {x y : X} (hx : active G x) (he : f x=f y) : x=y := by
  rcases (active_equiv G H f hB hH hom x).mp hx with ⟨v,hv⟩
  rcases hB (f x) v hv with ⟨a,b,ha,hb,hab,hfib⟩
  have hn : f x≠v := by intro he; exact hH v (he ▸ hv)
  have hx' : x=a := by
    rcases hfib x (Or.inl rfl) with h|h
    · exact h
    · exact False.elim (hn (by rw [h,hb]))
  have hy' : y=a := by
    rcases hfib y (Or.inl he.symm) with h|h
    · exact h
    · exact False.elim (hn (by rw [he,h,hb]))
  exact hx'.trans hy'.symm
theorem active_surjective (G : X→X→Prop) (H : Y→Y→Prop) (f : X→Y)
    (hB : BEP G H f) {u : Y} (hu : active H u) : ∃ a, active G a ∧ f a=u := by
  rcases hu with ⟨v,hv⟩
  rcases hB u v hv with ⟨a,b,ha,hb,hab,hfib⟩
  exact ⟨a,⟨b,hab⟩,ha⟩
theorem reflect (G : X→X→Prop) (H : Y→Y→Prop) (f : X→Y)
    (hB : BEP G H f) (hH : ∀ u, ¬H u u)
    (x y : X)
    (hy : H (f x) (f y)) : G x y := by
  rcases hB (f x) (f y) hy with ⟨a,b,ha,hb,hab,hfib⟩
  have hx : x=a := by
    rcases hfib x (Or.inl rfl) with h|h
    · exact h
    · exfalso
      apply hH (f y)
      simpa [h,hb] using hy
  have hy' : y=b := by
    rcases hfib y (Or.inr rfl) with h|h
    · exfalso; apply hH (f x); simpa [h,ha] using hy
    · exact h
  simpa [hx,hy'] using hab
#print axioms active_equiv
#print axioms active_injective
#print axioms active_surjective
#print axioms reflect
end LeanMathProofs.Range1701_1750.N1735
