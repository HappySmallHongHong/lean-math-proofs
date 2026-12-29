import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Basic
/-! Badawi (2016), DOI 10.1007/s13366-016-0283-9, opening sentence of §2.
Weakly prime ideals need not be semiprime; the introduction correctly
uses weakly semiprime. Verify both the corrected implication and exact
counterexample to the missing word. -/
namespace LeanMathProofs.Corrections.C0005
variable {R:Type*} [CommRing R]
def WP (I:Ideal R) : Prop := I≠⊤ ∧ ∀ a b:R,a*b≠0→a*b∈I→a∈I∨b∈I
def WS (I:Ideal R) : Prop := I≠⊤ ∧ ∀ a:R,a^2≠0→a^2∈I→a∈I
def SP (I:Ideal R) : Prop := I≠⊤ ∧ ∀ a:R,a^2∈I→a∈I
theorem corrected (I:Ideal R) (h:WP I) : WS I := by
  refine ⟨h.1,?_⟩
  intro a ne mem
  have M:=h.2 a a (by simpa [pow_two] using ne) (by simpa [pow_two] using mem)
  exact M.elim id id
theorem counterexample : WP (⊥:Ideal (ZMod 4)) ∧ ¬SP (⊥:Ideal (ZMod 4)) := by
  constructor
  · refine ⟨?_,?_⟩
    · intro H
      have M:(1:ZMod 4)∈(⊥:Ideal (ZMod 4)):=by rw [H];simp
      exact (by decide : (1:ZMod 4)≠0) (by simpa using M)
    · intro a b ne mem
      exact (ne (by simpa using mem)).elim
  · intro H
    have M:(2:ZMod 4)^2∈(⊥:Ideal (ZMod 4)):=by simp;decide
    exact (by simp;decide : (2:ZMod 4)∉(⊥:Ideal (ZMod 4))) (H.2 _ M)
#print axioms corrected
#print axioms counterexample
end LeanMathProofs.Corrections.C0005
