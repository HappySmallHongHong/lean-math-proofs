import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC Hypatia 2013 Q2(d). The touching condition means the
two parabolas intersect at exactly one abscissa. -/
namespace LeanMathProofs.Range0951_1000.N0957
theorem answer (a : ℝ) (ha : a<0)
    (h : ∃! x : ℝ, a*x^2+4=(x-3)^2+1) : a= -1/2 := by
  obtain ⟨x,hx,hu⟩ := h
  have hb : 1-a ≠ 0 := by linarith
  let y : ℝ := 6/(1-a)-x
  have hy : (1-a)*(y+x)=6 := by
    dsimp [y]
    field_simp
    ring
  have hxy : a*y^2+4=(y-3)^2+1 := by
    have hm : (y-x)*((1-a)*(y+x)-6)=0 := by rw [hy]; ring
    nlinarith
  have heq : y=x := hu y hxy
  rw [heq] at hy
  have ht : (1-a)*x=3 := by nlinarith
  have hm := congrArg (fun t : ℝ => t*x) ht
  have xx : x=2 := by nlinarith
  rw [xx] at ht
  linarith
theorem feasible : ∃! x : ℝ, (-1/2)*x^2+4=(x-3)^2+1 := by
  refine ⟨2,by norm_num,?_⟩
  intro y hy
  have hh : (y-2)^2=0 := by nlinarith
  exact sub_eq_zero.mp (pow_eq_zero hh)
#print axioms answer
#print axioms feasible
end LeanMathProofs.Range0951_1000.N0957
