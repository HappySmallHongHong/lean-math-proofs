import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Nov 2025, General Round Q9.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/gen/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/nov/gen/solutions.pdf#page=5
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1715

theorem solve (a b c : ℂ) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (h1 : (10*a+b)*(10*a+c)=a+1/a)
    (h2 : (10*b+a)*(10*b+c)=b+1/b)
    (h3 : (10*c+a)*(10*c+b)=c+1/c) : a*b*c=1/91 := by
  have e1 : 90*a^3+(10*(a+b+c)-1)*a^2+a*b*c-1=0 := by
    field_simp [ha] at h1
    linear_combination h1
  have e2 : 90*b^3+(10*(a+b+c)-1)*b^2+a*b*c-1=0 := by
    field_simp [hb] at h2
    linear_combination h2
  have e3 : 90*c^3+(10*(a+b+c)-1)*c^2+a*b*c-1=0 := by
    field_simp [hc] at h3
    linear_combination h3
  have d1 : (a-b)*(90*(a^2+a*b+b^2)+(10*(a+b+c)-1)*(a+b))=0 := by
    linear_combination e1-e2
  have d2 : (a-c)*(90*(a^2+a*c+c^2)+(10*(a+b+c)-1)*(a+c))=0 := by
    linear_combination e1-e3
  have p1 := (mul_eq_zero.mp d1).resolve_left (sub_ne_zero.mpr hab)
  have p2 := (mul_eq_zero.mp d2).resolve_left (sub_ne_zero.mpr hac)
  have d3 : (b-c)*(100*(a+b+c)-1)=0 := by linear_combination p1-p2
  have hs := (mul_eq_zero.mp d3).resolve_left (sub_ne_zero.mpr hbc)
  have hp : a*b+b*c+c*a=0 := by
    linear_combination -(p1-(a+b)*hs)/90
  have hf : 91*(a*b*c)-1=0 := by
    linear_combination e1-a^2*hs+90*a*hp
  linear_combination hf/91
#print axioms solve

end LeanMathProofs.Range1701_1750.N1715
