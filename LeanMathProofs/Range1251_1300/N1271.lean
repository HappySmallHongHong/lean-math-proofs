import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1271
def Weak (R : Type*) [Ring R] : Prop := ∀ x : R, ∃ u v e : R,
  u*u=1 ∧ v*v=1 ∧ e*e=e ∧ (x=u+v+e ∨ x=u+v-e)
def Clean (R : Type*) [Ring R] : Prop := ∀ x : R, ∃ u v e : R,
  u*u=1 ∧ v*v=1 ∧ e*e=e ∧ x=u+v+e
/-- Salim–Mahmood–Ali, IJMM 2025, 3682352, Theorem 2.
A weakly two-involution clean ring times a two-involution clean ring is weakly
two-involution clean. The second ring admits both signs by negating its involutions. -/
theorem product {R S : Type*} [Ring R] [Ring S] (hR : Weak R) (hS : Clean S) :
    Weak (R × S) := by
  intro x
  obtain ⟨u,v,e,hu,hv,he,hx⟩ := hR x.1
  rcases hx with hx|hx
  · obtain ⟨u',v',e',hu',hv',he',hx'⟩ := hS x.2
    exact ⟨(u,u'),(v,v'),(e,e'),Prod.ext hu hu',Prod.ext hv hv',
      Prod.ext he he',Or.inl (Prod.ext hx hx')⟩
  · obtain ⟨u',v',e',hu',hv',he',hx'⟩ := hS (-x.2)
    have hxx : x.2 = -u'+ -v'-e' := by
      calc
        _ = -(-x.2) := by simp
        _ = -(u'+v'+e') := by rw [hx']
        _ = _ := by abel
    exact ⟨(u,-u'),(v,-v'),(e,e'),Prod.ext hu (by simpa using hu'),
      Prod.ext hv (by simpa using hv'),Prod.ext he he',Or.inr (Prod.ext hx hxx)⟩
#print axioms product
end LeanMathProofs.Range1251_1300.N1271
