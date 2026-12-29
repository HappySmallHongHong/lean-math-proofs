import Mathlib.Tactic

/-! Linear expenditure system (Stone-Geary), exact equal two-good exponent
case of JGEA Appendix A1.2, surplus utility monotone in the product
(x-g₁)(y-g₂); positive prices and fixed positive income net of commitments.
No assertion about empirical consumption. -/
namespace LeanMathProofs.Range1251_1300.N1274
noncomputable def utility (g₁ g₂ x y : ℝ) := (x-g₁)*(y-g₂)

def Budget (p q g₁ g₂ m x y : ℝ) : Prop :=
  g₁≤x ∧ g₂≤y ∧ p*x+q*y=m
noncomputable def surplus (p q g₁ g₂ m : ℝ) := m-p*g₁-q*g₂
noncomputable def demand₁ (p q g₁ g₂ m : ℝ) := g₁+surplus p q g₁ g₂ m/(2*p)
noncomputable def demand₂ (p q g₁ g₂ m : ℝ) := g₂+surplus p q g₁ g₂ m/(2*q)

theorem optimal {p q g₁ g₂ m x y : ℝ} (hp : 0<p) (hq : 0<q)
    (h : Budget p q g₁ g₂ m x y) :
    utility g₁ g₂ x y ≤ (surplus p q g₁ g₂ m)^2/(4*p*q) := by
  have hd : 0<4*p*q := by positivity
  apply (le_div_iff₀ hd).2
  unfold utility surplus
  have hsum : m-p*g₁-q*g₂=p*(x-g₁)+q*(y-g₂) := by
    rw [← h.2.2]; ring
  rw [hsum]
  nlinarith [sq_nonneg (p*(x-g₁)-q*(y-g₂))]

theorem demand_feasible_attains {p q g₁ g₂ m : ℝ} (hp : 0<p) (hq : 0<q)
    (hs : 0≤surplus p q g₁ g₂ m) :
    Budget p q g₁ g₂ m (demand₁ p q g₁ g₂ m) (demand₂ p q g₁ g₂ m) ∧
      utility g₁ g₂ (demand₁ p q g₁ g₂ m) (demand₂ p q g₁ g₂ m) =
        (surplus p q g₁ g₂ m)^2/(4*p*q) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · unfold demand₁; linarith [div_nonneg hs (show 0≤2*p by positivity)]
  · unfold demand₂; linarith [div_nonneg hs (show 0≤2*q by positivity)]
  · unfold demand₁ demand₂ surplus
    field_simp
    ring
  · unfold demand₁ demand₂ utility
    field_simp
    ring

theorem nontrivial_model :
    demand₁ 2 3 1 2 20=4 ∧ demand₂ 2 3 1 2 20=4 ∧
      Budget 2 3 1 2 20 4 4 := by norm_num [demand₁,demand₂,surplus,Budget]
#print axioms optimal
#print axioms demand_feasible_attains
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1274
