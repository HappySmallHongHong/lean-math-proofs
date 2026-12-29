import Mathlib.Tactic
/-! Newman–Girvan, Finding and evaluating community structure in
networks, Phys Rev E 69,026113 (2004), modularity Q=Σ(e_ii-a_i²).
Two groups, symmetric normalized edge mixing table (a,b;b,c), all
entries nonnegative, a+c+2b=1. -/
namespace LeanMathProofs.Range1251_1300.N1257
def Valid (a b c : ℝ) := 0≤a ∧ 0≤b ∧ 0≤c ∧ a+c+2*b=1
noncomputable def Q (a b c : ℝ) := a+c-(a+b)^2-(c+b)^2

theorem determinant_formula {a b c : ℝ} (h : Valid a b c) :
    Q a b c=2*(a*c-b^2) := by
  unfold Q
  have hsum := h.2.2.2
  nlinarith [congrArg (fun t : ℝ => t^2) hsum]

theorem sharp_bounds {a b c : ℝ} (h : Valid a b c) :
    -(1/2 : ℝ) ≤ Q a b c ∧ Q a b c≤1/2 := by
  rcases h with ⟨ha,hb,hc,hs⟩
  constructor
  · rw [determinant_formula ⟨ha,hb,hc,hs⟩]
    have hb' : b ≤ 1/2 := by linarith
    nlinarith [mul_nonneg ha hc, mul_nonneg hb (show 0≤1/2-b by linarith)]
  · unfold Q
    nlinarith [sq_nonneg (a-c), congrArg (fun t : ℝ => t^2) hs]

theorem nontrivial_models : Valid (1/2) 0 (1/2) ∧ Q (1/2) 0 (1/2)=1/2 ∧
    Valid 0 (1/2) 0 ∧ Q 0 (1/2) 0=-(1/2) := by
  norm_num [Valid,Q]
#print axioms determinant_formula
#print axioms sharp_bounds
#print axioms nontrivial_models
end LeanMathProofs.Range1251_1300.N1257
