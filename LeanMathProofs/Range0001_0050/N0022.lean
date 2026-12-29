import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
T. Ando (2010), as reproduced and strengthened by Shi-Chang Shi and Yu-Dong Wu,
Acta Math. Acad. Paedagog. Nyiregyhaziensis 28 (2012), pp.21–24, theorem 1.2(1), eq.1.2, remark 1.
https://epa.oszk.hu/05400/05408/00029/pdf/EPA05408_AMAPN_2012_1_21-24.pdf
-/
namespace LeanMathProofs.Range0001_0050.N0022

noncomputable section
def lhs (x y z t : ℝ) : ℝ :=
  x^4+y^4+z^4+(t^2+8)/4*(x^2*y^2+y^2*z^2+z^2*x^2)+
    t*(t-2)/2*(x+y+z)*x*y*z
def rhs (x y z t : ℝ) : ℝ :=
  t*(x*y*(x^2+y^2)+y*z*(y^2+z^2)+z*x*(z^2+x^2))

theorem solution (x y z t : ℝ) :
    rhs x y z t ≤ lhs x y z t ∧
      (lhs x y z t=rhs x y z t ↔ 2*(x^2+y^2+z^2)=t*(x*y+y*z+z*x)) := by
  have hgap : lhs x y z t-rhs x y z t =
      (2*(x^2+y^2+z^2)-t*(x*y+y*z+z*x))^2/4 := by
    unfold lhs rhs
    ring
  have hn := sq_nonneg (2*(x^2+y^2+z^2)-t*(x*y+y*z+z*x))
  constructor
  · linarith
  · constructor
    · intro he
      have hz : (2*(x^2+y^2+z^2)-t*(x*y+y*z+z*x))^2=0 := by linarith
      have hz' := pow_eq_zero hz
      linarith
    · intro he
      rw [sub_eq_zero.mpr he] at hgap
      norm_num at hgap
      linarith

#print axioms solution
end
end LeanMathProofs.Range0001_0050.N0022
