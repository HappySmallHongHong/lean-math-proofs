import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# CSMC 2023 B1(d)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023CSMC.html
Normalize A=(0,0), B=(7,0), D=(0,10), C=(17,10).
For P=(0,h), Q=(x,h) on BC, 0≤h≤10 and x=7+h, so PQ=x.
The upper/lower trapezoid areas are (7+x)h/2 and (x+17)(10-h)/2.
Their equality determines x uniquely.
-/
namespace LeanMathProofs.Range0251_0300.N0276
def Config (x h : ℝ) : Prop :=
  0≤h ∧ h≤10 ∧ x=7+h ∧ (7+x)*h/2=(x+17)*(10-h)/2
theorem equal_area_length_iff (x : ℝ) : (∃ h,Config x h) ↔ x=13 := by
  constructor
  · rintro ⟨h,h0,h10,hx,he⟩
    have hh : h=x-7 := by linarith
    rw [hh] at he
    have hf : (x-13)*(x+13)=0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hf with h | h <;> linarith
  · rintro rfl
    exact ⟨6,by norm_num [Config]⟩
#print axioms equal_area_length_iff
end LeanMathProofs.Range0251_0300.N0276
