import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022FermatContest.html
Q19. Normalize R=(0,0), P=(0,12), Q=(16,0), M=(8,6).
N=(x,0) lies on QR. Orthogonality MN,PQ means dot product
( x-8,-6 )·(16,-12)=0. Area PNR=12*x/2. -/
namespace LeanMathProofs.Range0501_0550.N0537
def config (x : ℝ) : Prop := 0≤x ∧ x≤16 ∧ (x-8)*16+(-6)*(-12)=0
theorem ordinate (x : ℝ) : config x ↔ x=7/2 := by
  unfold config
  constructor
  · rintro ⟨_,_,h⟩
    linarith
  · rintro rfl
    norm_num
theorem area (x : ℝ) (h : config x) : 12*x/2=21 := by
  rw [(ordinate x).mp h]
  norm_num
#print axioms ordinate
#print axioms area
end LeanMathProofs.Range0501_0550.N0537
