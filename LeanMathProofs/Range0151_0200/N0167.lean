import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Euclid 2015 Q5(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2015/2015EuclidContest.html
Normalize A=(0,0), B=(t,0), C=(0,t). D=(t-9,0), E=(0,t-8).
The given right angle and AB=AC=DE=t yield the squared distance equation.
The segment conditions are t≥9 and t≥8.
-/
namespace LeanMathProofs.Range0151_0200.N0167
def Config (t : ℝ) : Prop := 9≤t ∧ 8≤t ∧ (t-9)^2+(t-8)^2=t^2
theorem length_iff (t : ℝ) : Config t ↔ t=29 := by
  constructor
  · rintro ⟨h9,h8,he⟩
    have hf : (t-5)*(t-29)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with hf | hf <;> linarith
  · rintro rfl
    norm_num [Config]
#print axioms length_iff
end LeanMathProofs.Range0151_0200.N0167
