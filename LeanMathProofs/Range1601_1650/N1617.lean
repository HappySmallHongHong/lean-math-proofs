import Mathlib
namespace LeanMathProofs.Range1601_1650.N1617
/- Darmaji et al., EJGTA 2026, Lemma 2.1. Restriction of a locating-
dominating set through an amalgamation. Copy boundary conditions explicit. -/
def LD {V : Type*} (R : V → V → Prop) (S : Finset V) : Prop :=
  (∀ x ∉ S, ∃ z ∈ S, R x z) ∧
  (∀ x ∉ S, ∀ y ∉ S, x ≠ y → ∃ z ∈ S, ¬ (R x z ↔ R y z))

theorem restriction_bound {V W : Type*} [DecidableEq V] [DecidableEq W]
    (R : V → V → Prop) (G : W → W → Prop)
    (i : V → W) (hi : Function.Injective i) (T : Finset W)
    (B J : Finset V) (hT : LD G T)
    (hout : ∀ x ∉ B ∪ J, i x ∉ T)
    (hlift : ∀ w ∈ T, ∀ x ∉ B ∪ J, G (i x) w →
      ∃ z ∈ B ∪ J, ∀ y ∉ B ∪ J, G (i y) w ↔ R y z)
    (lambda : ℕ) (hmin : ∀ S, LD R S → lambda ≤ S.card) :
    lambda - J.card ≤ B.card := by
  classical
  have hld : LD R (B ∪ J) := by
    constructor
    · intro x hx
      obtain ⟨w,hw,hedge⟩ := hT.1 _ (hout x hx)
      obtain ⟨z,hz,hiff⟩ := hlift w hw x hx hedge
      exact ⟨z,hz,(hiff x hx).mp hedge⟩
    · intro x hx y hy hxy
      obtain ⟨w,hw,hdiff⟩ := hT.2 _ (hout x hx) _ (hout y hy)
        (fun eq => hxy (hi eq))
      by_cases h : G (i x) w
      · obtain ⟨z,hz,hiff⟩ := hlift w hw x hx h
        exact ⟨z,hz,fun eq => hdiff ((hiff x hx).trans (eq.trans (hiff y hy).symm))⟩
      · have h' : G (i y) w := by
          by_contra hy'
          exact hdiff (iff_of_false h hy')
        obtain ⟨z,hz,hiff⟩ := hlift w hw y hy h'
        exact ⟨z,hz,fun eq => hdiff ((hiff x hx).trans (eq.trans (hiff y hy).symm))⟩
  have h1 := hmin _ hld
  have h2 := Finset.card_union_le B J
  omega

#print axioms restriction_bound
end LeanMathProofs.Range1601_1650.N1617
