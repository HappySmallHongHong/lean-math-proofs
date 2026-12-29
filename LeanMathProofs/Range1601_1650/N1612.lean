import Mathlib
namespace LeanMathProofs.Range1601_1650.N1612
/- Cuypers, EJGTA 2026, Lemma 2.1: twin quotient is twin-free.
Apply to open adjacency or reflexivized adjacency for closed twins. -/
def twinSetoid {V : Type*} (R : V → V → Prop) : Setoid V where
  r u v := ∀ w, R u w ↔ R v w
  iseqv := ⟨fun _ _ => Iff.rfl, fun h w => (h w).symm,
    fun h k w => (h w).trans (k w)⟩

def quotientAdj {V : Type*} (R : V → V → Prop)
    (hs : Symmetric R) : Quotient (twinSetoid R) → Quotient (twinSetoid R) → Prop :=
  fun x y => Quotient.liftOn₂ x y R (by
    intro a b c d h k
    change (∀ w, R a w ↔ R c w) at h
    change (∀ w, R b w ↔ R d w) at k
    apply propext
    exact (h b).trans ⟨fun hcb => hs ((k c).mp (hs hcb)),
      fun hcd => hs ((k c).mpr (hs hcd))⟩)

theorem quotient_twin_free {V : Type*} (R : V → V → Prop) (hs : Symmetric R)
    (x y : Quotient (twinSetoid R))
    (h : ∀ z, quotientAdj R hs x z ↔ quotientAdj R hs y z) : x = y := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      intro w
      exact h (Quotient.mk _ w)

theorem reflexive_extension_symmetric {V : Type*} (R : V → V → Prop)
    (hs : Symmetric R) : Symmetric (fun u v => u = v ∨ R u v) := by
  intro u v h
  exact h.elim (fun e => Or.inl e.symm) (fun e => Or.inr (hs e))

#print axioms quotient_twin_free
#print axioms reflexive_extension_symmetric
end LeanMathProofs.Range1601_1650.N1612
