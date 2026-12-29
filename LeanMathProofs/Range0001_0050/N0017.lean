import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Euclid 2026, Q9(b): at most two isosceles triangle shapes

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html

An isosceles triangle up to congruence is represented by its positive base,
positive equal side length and positive altitude. The altitude to the base
bisects it, so the Pythagorean equation is exactly the realizability
condition. Conversely, placing the base vertices at (-b/2,0),(b/2,0) and
the apex at (0,h) realizes every such shape. Area and perimeter are defined
from their ordinary geometric formulas. Congruence is equality of side
lengths, including the base; for equilateral triangles the choice of base
does not affect the data.
-/
namespace LeanMathProofs.Range0001_0050.N0017

structure Shape where
  base : ℝ
  side : ℝ
  altitude : ℝ
  base_pos : 0 < base
  side_pos : 0 < side
  altitude_pos : 0 < altitude
  pythagoras : altitude^2 + (base/2)^2 = side^2

noncomputable def Shape.area (T : Shape) : ℝ := T.base*T.altitude/2
noncomputable def Shape.perimeter (T : Shape) : ℝ := 2*T.side + T.base
def Congruent (T U : Shape) : Prop := T.base = U.base ∧ T.side = U.side

lemma squared_area_formula (T : Shape) (A P : ℝ)
    (hA : T.area = A) (hP : T.perimeter = P) :
    T.base^2 * (P^2 - 2*P*T.base) = 16*A^2 := by
  unfold Shape.area at hA
  unfold Shape.perimeter at hP
  calc
    T.base^2 * (P^2 - 2*P*T.base) =
        4*T.base^2 * (T.side^2 - (T.base/2)^2) := by rw [← hP]; ring
    _ = 4*T.base^2 * T.altitude^2 := by
      have ht : T.side^2 - (T.base/2)^2 = T.altitude^2 := by linarith [T.pythagoras]
      rw [ht]
    _ = 16*(T.base*T.altitude/2)^2 := by ring
    _ = 16*A^2 := by rw [hA]

lemma equal_area_distinct_bases (A P x y : ℝ) (hP : 0 < P)
    (hx : x^2 * (P^2 - 2*P*x) = 16*A^2)
    (hy : y^2 * (P^2 - 2*P*y) = 16*A^2)
    (hne : x ≠ y) : P*(x+y) = 2*(x^2+x*y+y^2) := by
  have hfac : (x-y)*(P*(P*(x+y) - 2*(x^2+x*y+y^2))) = 0 := by
    linear_combination hx - hy
  have hz := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hz' := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hP)
  linarith

theorem at_most_two_congruence_classes
    (A P : ℝ) (hP : 0 < P) (X Y Z : Shape)
    (hAX : X.area = A) (hAY : Y.area = A) (hAZ : Z.area = A)
    (hPX : X.perimeter = P) (hPY : Y.perimeter = P) (hPZ : Z.perimeter = P) :
    Congruent X Y ∨ Congruent Y Z ∨ Congruent X Z := by
  have hcon (T U : Shape) (hT : T.perimeter = P) (hU : U.perimeter = P)
      (h : T.base = U.base) : Congruent T U := by
    unfold Congruent
    refine ⟨h, ?_⟩
    unfold Shape.perimeter at hT hU
    linarith
  by_cases hxy : X.base = Y.base
  · exact Or.inl (hcon X Y hPX hPY hxy)
  by_cases hyz : Y.base = Z.base
  · exact Or.inr (Or.inl (hcon Y Z hPY hPZ hyz))
  by_cases hxz : X.base = Z.base
  · exact Or.inr (Or.inr (hcon X Z hPX hPZ hxz))
  exfalso
  have hx := squared_area_formula X A P hAX hPX
  have hy := squared_area_formula Y A P hAY hPY
  have hz := squared_area_formula Z A P hAZ hPZ
  have e1 := equal_area_distinct_bases A P X.base Y.base hP hx hy hxy
  have e2 := equal_area_distinct_bases A P Y.base Z.base hP hy hz hyz
  have hfac : (X.base-Z.base) * (P-2*(X.base+Y.base+Z.base)) = 0 := by
    linear_combination e1-e2
  have hp' : P = 2*(X.base+Y.base+Z.base) := by
    have hz' := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hxz)
    linarith
  rw [hp'] at e1
  nlinarith [mul_pos X.base_pos Y.base_pos, mul_pos X.base_pos Z.base_pos,
    mul_pos Y.base_pos Z.base_pos]

#print axioms at_most_two_congruence_classes
end LeanMathProofs.Range0001_0050.N0017
