import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- A. R. Goswami and Zs. Páles, JMI 17 (2023), Corollary 4.2,
   https://files.ele-math.com/articles/jmi-17-31.pdf#page=12.
   The power error Φ_p(t)=t^p for t>0, Φ_p(0)=0 has the Γ property iff p≤2. -/
namespace LeanMathProofs.Range0751_0800.N0781
noncomputable def P (p t:ℝ) := if t=0 then 0 else t^p
def Gamma (f:ℝ→ℝ) : Prop := ∀ x y:ℝ,0≤x→0<y→f (x+y)≤ f x+((2*x+y)/y)*f y
theorem solution (p:ℝ) : Gamma (P p) ↔ p≤2 := by
  constructor
  · intro h
    have H := h 1 1 (by norm_num) (by norm_num)
    norm_num [P] at H
    exact (Real.rpow_le_rpow_left_iff (by norm_num : 1<(2:ℝ))).mp (show (2:ℝ)^p≤(2:ℝ)^(2:ℝ) by norm_num; exact H)
  · intro hp x y hx hy
    rcases eq_or_lt_of_le hx with h|h
    · subst x
      simp [P,hy.ne',div_self hy.ne']
    have e (t:ℝ) (ht:0<t) : P p t=t^2*t^(p-2) := by
      rw [P,if_neg ht.ne',←Real.rpow_natCast,←Real.rpow_add ht]
      congr 1
      ring
    have hz : 0<x+y := by positivity
    have Hx : (x+y)^(p-2)≤x^(p-2) := Real.rpow_le_rpow_of_exponent_nonpos h (by linarith) (by linarith)
    have Hy : (x+y)^(p-2)≤y^(p-2) := Real.rpow_le_rpow_of_exponent_nonpos hy (by linarith) (by linarith)
    rw [e _ hz,e _ h,e _ hy]
    have A := mul_le_mul_of_nonneg_left Hx (sq_nonneg x)
    have B := mul_le_mul_of_nonneg_left Hy (show 0≤(2*x+y)*y by positivity)
    calc
      _ = x^2*(x+y)^(p-2)+(2*x+y)*y*(x+y)^(p-2) := by ring
      _ ≤ x^2*x^(p-2)+(2*x+y)*y*y^(p-2) := add_le_add A B
      _ = _ := by field_simp [hy.ne']; ring
#print axioms solution
end LeanMathProofs.Range0751_0800.N0781
