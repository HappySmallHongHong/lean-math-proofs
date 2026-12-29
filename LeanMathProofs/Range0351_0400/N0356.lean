import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
namespace LeanMathProofs.Range0351_0400.N0356
-- n side count, integer angle parameter x, positive integer a,b.
def Valid (n a b x : ℤ) : Prop :=
  3≤n ∧ 0<a ∧ 0<b ∧ a+b=29 ∧
  n*(2*x+6)=360 ∧ a*x+b+2*x+6=180
theorem solution (n a b x : ℤ) (h : Valid n a b x) :
    n=12∧a=11∧b=18∧x=12 := by
  obtain ⟨hn,ha,hb,hab,hangle,hinside⟩ := h
  have hp : (a+2)*(x-1)=143 := by nlinarith
  have hx : 1<x := by
    by_contra hh
    have hh' : (a+2)*(x-1)≤0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  have hx' : x<60 := by
    by_contra hh
    have hh' := mul_le_mul_of_nonneg_right (show 3≤n by omega) (show 0≤2*x+6 by omega)
    nlinarith
  have ha' : a<29 := by omega
  have hax : (a=9∧x=14)∨(a=11∧x=12) := by
    interval_cases a <;> norm_num at hp ⊢ <;> omega
  rcases hax with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hangle ⊢ <;> omega
theorem diagonals (n a b x : ℤ) (h : Valid n a b x) : n*(n-3)/2=54 := by
  obtain ⟨rfl,_,_,_⟩ := solution n a b x h
  decide
theorem attained : Valid 12 11 18 12 := by norm_num [Valid]
end LeanMathProofs.Range0351_0400.N0356
#print axioms LeanMathProofs.Range0351_0400.N0356.solution
#print axioms LeanMathProofs.Range0351_0400.N0356.diagonals
#print axioms LeanMathProofs.Range0351_0400.N0356.attained
