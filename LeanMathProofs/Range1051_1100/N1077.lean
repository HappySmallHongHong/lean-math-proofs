import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Loomes and Sugden, Regret Theory: An Alternative Theory of Rational Choice
under Uncertainty (1982), DOI10.2307/2232669. Pairwise regret representation
in utility coordinates, three equally likely states. Odd increasing regret
comparison function, with superadditivity for positive differences. -/
noncomputable section
namespace LeanMathProofs.Range1051_1100.N1077
structure Regret where
  Q : ℝ → ℝ
  odd : ∀ x, Q (-x)= -Q x
  increasing : StrictMono Q
  superadd : ∀ x y, 0≤x → 0≤y → Q x+Q y≤Q (x+y)
abbrev Act := ℝ×ℝ×ℝ
def diff (R : Regret) (a b : Act) :=
  R.Q (a.1-b.1)+R.Q (a.2.1-b.2.1)+R.Q (a.2.2-b.2.2)
def preferred (R : Regret) (a b : Act) : Prop := 0<diff R a b
theorem antisymmetricComparison (R : Regret) (a b : Act) :
    diff R a b= -diff R b a := by
  unfold diff
  rw [show a.1-b.1= -(b.1-a.1) by ring,
    show a.2.1-b.2.1= -(b.2.1-a.2.1) by ring,
    show a.2.2-b.2.2= -(b.2.2-a.2.2) by ring,R.odd,R.odd,R.odd]
  ring
def cubic : Regret where
  Q x := x^3
  odd x := by ring
  increasing := by
    intro a b h
    have hh : 0<(b-a)^2 := sq_pos_of_pos (sub_pos.mpr h)
    have hq : 0<a^2+a*b+b^2 := by nlinarith [sq_nonneg (a+b)]
    change a^3 < b^3
    nlinarith [mul_pos (sub_pos.mpr h) hq]
  superadd x y hx hy := by
    have h : 0≤x*y*(x+y) := mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)
    nlinarith
theorem cyclicWitness :
    preferred cubic (0,1,3) (1,3,0) ∧
    preferred cubic (1,3,0) (3,0,1) ∧
    preferred cubic (3,0,1) (0,1,3) := by
  norm_num [preferred,diff,cubic]
#print axioms antisymmetricComparison
#print axioms cubic
#print axioms cyclicWitness
end LeanMathProofs.Range1051_1100.N1077
