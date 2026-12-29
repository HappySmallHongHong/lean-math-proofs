import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# CIMC 2020 B2(a)(iii)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2020/2020CIMC.html
Tank A has base area 80 and initial depth 6; Tank B has base area 45,
capacity 360, initially empty. Both drain/fill at 4 volume units/sec,
so before B fills at t=90 their depths are (480−4t)/80 and 4t/45.
After B fills its depth 8 exceeds every possible depth of A; no new
equal-depth event is possible. The physical interval is t∈[0,90].
-/
namespace LeanMathProofs.Range0401_0450.N0407
def Config (t d : ℝ) : Prop :=
  0≤t ∧ t≤90 ∧ d=(480-4*t)/80 ∧ d=4*t/45
theorem equal_depth (t d : ℝ) (h : Config t d) :
    t=216/5 ∧ d=96/25 := by
  rcases h with ⟨_,_,h1,h2⟩
  exact ⟨by linarith,by linarith⟩
theorem attainable : Config (216/5) (96/25) := by norm_num [Config]
#print axioms equal_depth
#print axioms attainable
end LeanMathProofs.Range0401_0450.N0407
