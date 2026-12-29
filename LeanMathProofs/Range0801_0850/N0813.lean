import Mathlib.Tactic
/-! COMC 2017 B1, official CMS p.5. https://cms.math.ca/wp-content/uploads/2024/06/comc2017-official-solutions-en.pdf#page=5
The two players attempt a,b throws and succeed u,v times. Exact rates 1/3,3/5. -/
namespace LeanMathProofs.Range0801_0850.N0813
def Feasible (a b u v : ℕ) : Prop :=
  0<a ∧ 0<b ∧ a+b=105 ∧ 3*u=a ∧ 5*v=3*b
theorem upper (a b u v : ℕ) (h : Feasible a b u v) : u+v ≤ 59 := by
  rcases h with ⟨ha,hb,hs,hu,hv⟩
  omega
theorem attained : Feasible 15 90 5 54 ∧ (5:ℕ)+54=59 := by norm_num [Feasible]
#print axioms upper
#print axioms attained
end LeanMathProofs.Range0801_0850.N0813
