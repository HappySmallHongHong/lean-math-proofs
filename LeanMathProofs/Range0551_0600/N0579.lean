import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi

namespace LeanMathProofs.Range0551_0600.N0579

def solution (a b c : ℕ) : Prop :=
  0<a ∧ a≤9 ∧ b≤9 ∧ c≤9 ∧ 100*a+10*b+c=a+b^2+c^3

theorem upper (a b c : ℕ) (h : solution a b c) :
    100*a+10*b+c≤598 := by
  rcases h with ⟨ha,ha',hb,hc,he⟩
  have H : ∀ a b c : Fin 10, 0<a.val →
      100*a.val+10*b.val+c.val=a.val+b.val^2+c.val^3 →
        100*a.val+10*b.val+c.val≤598 := by decide +kernel
  exact H ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ha he

theorem attained : solution 5 9 8 := by unfold solution; decide

#print axioms upper
#print axioms attained
end LeanMathProofs.Range0551_0600.N0579
