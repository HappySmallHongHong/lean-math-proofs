import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-! Chesneau (2026), Theorem 4.1. https://doi.org/10.28924/ada/ma.6.21 -/
namespace LeanMathProofs.Range0201_0250.N0218
noncomputable def lhs (A B C X Y Z : ℝ) := A/(Y+Z)+B/(Z+X)+C/(X+Y)
noncomputable def rhs (A B C X Y Z : ℝ) := ((B+C)/(Y+Z)+(C+A)/(Z+X)+(A+B)/(X+Y))/2
theorem gap (A B C X Y Z : ℝ) (hx : 0<X) (hy : 0<Y) (hz : 0<Z) :
    2*(lhs A B C X Y Z-rhs A B C X Y Z) =
    (A-B)*(X-Y)/((X+Z)*(Y+Z))+
    (B-C)*(Y-Z)/((Y+X)*(Z+X))+
    (C-A)*(Z-X)/((Z+Y)*(X+Y)) := by
  unfold lhs rhs
  have hxy : X+Y ≠ 0 := by positivity
  have hyx : Y+X ≠ 0 := by positivity
  have hyz : Y+Z ≠ 0 := by positivity
  have hzy : Z+Y ≠ 0 := by positivity
  have hzx : Z+X ≠ 0 := by positivity
  have hxz : X+Z ≠ 0 := by positivity
  field_simp
  ring
private theorem same (a b p r : ℝ) (ha : 0<a) (hb : 0<b) (h : 0 ≤ p*r) :
    0 ≤ (a^p-b^p)*(a^r-b^r) := by
  rcases mul_nonneg_iff.mp h with ⟨hp,hr⟩ | ⟨hp,hr⟩
  · rcases le_total a b with hab|hba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha.le hab hp)) (sub_nonpos.mpr (Real.rpow_le_rpow ha.le hab hr))
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hp)) (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hr))
  · rcases le_total a b with hab|hba
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab hp)) (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab hr))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hba hp)) (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hba hr))
private theorem opp (a b p r : ℝ) (ha : 0<a) (hb : 0<b) (h : p*r ≤ 0) :
    (a^p-b^p)*(a^r-b^r) ≤ 0 := by
  rcases mul_nonpos_iff.mp h with ⟨hp,hr⟩ | ⟨hp,hr⟩
  · rcases le_total a b with hab|hba
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.rpow_le_rpow ha.le hab hp)) (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab hr))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hp)) (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hba hr))
  · rcases le_total a b with hab|hba
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab hp)) (sub_nonpos.mpr (Real.rpow_le_rpow ha.le hab hr))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hba hp)) (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hba hr))
theorem solution (a b c p q : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (0≤p*q → rhs (a^p) (b^p) (c^p) (a^q) (b^q) (c^q) ≤ lhs (a^p) (b^p) (c^p) (a^q) (b^q) (c^q)) ∧
    (p*q≤0 → lhs (a^p) (b^p) (c^p) (a^q) (b^q) (c^q) ≤ rhs (a^p) (b^p) (c^p) (a^q) (b^q) (c^q)) := by
  have he := gap (a^p) (b^p) (c^p) (a^q) (b^q) (c^q)
    (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hc _)
  constructor
  · intro h
    have k (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
        0≤(x^p-y^p)*(x^q-y^q)/((x^q+z^q)*(y^q+z^q)) :=
      div_nonneg (same x y p q hx hy h) (by positivity)
    linarith [k a b c ha hb hc,k b c a hb hc ha,k c a b hc ha hb]
  · intro h
    have k (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
        (x^p-y^p)*(x^q-y^q)/((x^q+z^q)*(y^q+z^q))≤0 :=
      div_nonpos_of_nonpos_of_nonneg (opp x y p q hx hy h) (by positivity)
    linarith [k a b c ha hb hc,k b c a hb hc ha,k c a b hc ha hb]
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
theorem equality_zero_p (X Y Z : ℝ) (hx : 0<X) (hy : 0<Y) (hz : 0<Z) :
    lhs 1 1 1 X Y Z=rhs 1 1 1 X Y Z := by
  have h := gap 1 1 1 X Y Z hx hy hz
  simp at h
  linarith
#print axioms equality_zero_p
#print axioms equality_at_equal
#print axioms gap
#print axioms solution
end LeanMathProofs.Range0201_0250.N0218
