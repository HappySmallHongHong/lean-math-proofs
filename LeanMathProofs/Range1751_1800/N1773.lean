import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Feb 2025 Guts Q22.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/problems.pdf#page=3
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/solutions.pdf#page=10
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1773
open BigOperators

noncomputable def lower : ℝ := (-5-Real.sqrt 5)/2
noncomputable def upper : ℝ := (-5+Real.sqrt 5)/2
def admissible (x : ℝ) : Prop := ∃ a b c:ℝ,a^2*(b+c)=1 ∧ b^2*(c+a)=2 ∧ c^2*(a+b)=5 ∧ x=a*b*c
theorem rootclass (x:ℝ) (h:admissible x) : x=1 ∨ x=lower ∨ x=upper := by
  rcases h with ⟨a,b,c,h1,h2,h3,rfl⟩
  have e : (a*b*c)^2*((a*b*c)+4)=5 := by
    have hp : (a^2*(b+c))*(b^2*(c+a))*(c^2*(a+b))=10 := by rw [h1,h2,h3]; norm_num
    linear_combination (hp-(a*b*c)^2*h1-(a*b*c)^2*h2-(a*b*c)^2*h3)/2
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hf : (a*b*c-1)*(a*b*c-lower)*(a*b*c-upper)=0 := by
    unfold lower upper; linear_combination e-(a*b*c-1)/4*hs
  rcases mul_eq_zero.mp hf with hh|hh
  · rcases mul_eq_zero.mp hh with hh|hh
    · left; linarith
    · right; left; linarith
  · right; right; linarith
theorem minimum (h : ∃ x y z:ℝ,admissible x ∧ admissible y ∧ admissible z ∧ x≠y ∧ x≠z ∧ y≠z) :
    admissible lower ∧ ∀ t,admissible t→lower≤t := by
  rcases h with ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩
  have hl : admissible lower := by
    rcases rootclass x hx with h1|h1|h1 <;> rcases rootclass y hy with h2|h2|h2 <;> rcases rootclass z hz with h3|h3|h3 <;> subst_vars <;> first | contradiction | assumption
  refine ⟨hl,?_⟩
  intro t ht
  rcases rootclass t ht with rfl|rfl|rfl <;> simp only [lower,upper] <;> have hs:=Real.sqrt_nonneg (5:ℝ) <;> linarith
#print axioms rootclass
#print axioms minimum

end LeanMathProofs.Range1751_1800.N1773
