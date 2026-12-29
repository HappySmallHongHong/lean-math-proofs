import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-! Chesneau (2026) Theorem 3.1. https://doi.org/10.28924/ada/ma.6.21 -/
namespace LeanMathProofs.Range0201_0250.N0220
noncomputable def lhs (A B C X Y Z : ℝ) :=
  (2*A*X+X*(B+C))/(Y+Z)+(2*B*Y+Y*(C+A))/(Z+X)+(2*C*Z+Z*(A+B))/(X+Y)
noncomputable def rhs (A B C X Y Z : ℝ) :=
  (B*Y+C*Z)/(Y+Z)+(C*Z+A*X)/(Z+X)+(A*X+B*Y)/(X+Y)+A+B+C
theorem gap (A B C X Y Z : ℝ) (hx : 0<X) (hy : 0<Y) (hz : 0<Z) :
    lhs A B C X Y Z-rhs A B C X Y Z =
    (A+B)*(X-Y)^2/((X+Z)*(Y+Z))+
    (B+C)*(Y-Z)^2/((Y+X)*(Z+X))+
    (C+A)*(Z-X)^2/((Z+Y)*(X+Y)) := by
  unfold lhs rhs
  have hxy : X+Y ≠ 0 := by positivity
  have hyx : Y+X ≠ 0 := by positivity
  have hyz : Y+Z ≠ 0 := by positivity
  have hzy : Z+Y ≠ 0 := by positivity
  have hzx : Z+X ≠ 0 := by positivity
  have hxz : X+Z ≠ 0 := by positivity
  field_simp
  ring
theorem solution (a b c p q : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (b^(2*p+q)+c^(2*p+q))/(b^q+c^q)+(c^(2*p+q)+a^(2*p+q))/(c^q+a^q)+
      (a^(2*p+q)+b^(2*p+q))/(a^q+b^q)+a^(2*p)+b^(2*p)+c^(2*p) ≤
    (2*a^(2*p+q)+a^q*(b^(2*p)+c^(2*p)))/(b^q+c^q)+
      (2*b^(2*p+q)+b^q*(c^(2*p)+a^(2*p)))/(c^q+a^q)+
      (2*c^(2*p+q)+c^q*(a^(2*p)+b^(2*p)))/(a^q+b^q) := by
  simp only [Real.rpow_add ha,Real.rpow_add hb,Real.rpow_add hc]
  change rhs (a^(2*p)) (b^(2*p)) (c^(2*p)) (a^q) (b^q) (c^q) ≤ _
  have he := gap (a^(2*p)) (b^(2*p)) (c^(2*p)) (a^q) (b^q) (c^q)
    (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hc _)
  have h : 0 ≤ (a^(2*p)+b^(2*p))*(a^q-b^q)^2/((a^q+c^q)*(b^q+c^q))+
    (b^(2*p)+c^(2*p))*(b^q-c^q)^2/((b^q+a^q)*(c^q+a^q))+
    (c^(2*p)+a^(2*p))*(c^q-a^q)^2/((c^q+b^q)*(a^q+b^q)) := by positivity
  unfold lhs rhs at he
  unfold rhs
  simp only [mul_assoc] at he ⊢
  linarith
theorem equality_at_equal (A X : ℝ) (hx : 0<X) :
    lhs A A A X X X=rhs A A A X X X := by
  have h := gap A A A X X X hx hx hx
  simp at h
  linarith
theorem equality_zero_q (A B C : ℝ) :
    lhs A B C 1 1 1=rhs A B C 1 1 1 := by
  have h := gap A B C 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith
#print axioms equality_zero_q
#print axioms equality_at_equal
#print axioms gap
#print axioms solution
end LeanMathProofs.Range0201_0250.N0220
