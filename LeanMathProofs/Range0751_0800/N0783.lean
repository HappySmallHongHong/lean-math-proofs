import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! CEMC 2023 Hypatia Q2(b).
A=(0,0), B=(0,2), C=(15,2), D=(15,0), F=(f,2).
G=(f*s,2*s) lies on AF, and on BD iff f*s=15*(1−s).
The two ordinary triangle areas are absolute coordinate determinants/2.
-/
namespace LeanMathProofs.Range0751_0800.N0783
noncomputable def areaFGD (f s : ℝ) : ℝ :=
  |(f*s-f)*(0-2)-(15-f)*(2*s-2)|/2
noncomputable def areaABG (f s : ℝ) : ℝ := |0*(2*s)-2*(f*s)|/2

theorem answer (f s : ℝ) (hf : 0≤f) (hs0 : 0≤s) (hs1 : s≤1)
    (hinter : f*s=15*(1-s)) (harea : areaFGD f s=5) : areaABG f s=5 := by
  unfold areaFGD at harea
  unfold areaABG
  have he : (f*s-f)*(0-2)-(15-f)*(2*s-2)=30*(1-s) := by ring
  rw [he,abs_of_nonneg (by linarith : 0≤30*(1-s))] at harea
  have hn : 0≤f*s := mul_nonneg hf hs0
  rw [abs_of_nonpos (by linarith : 0*(2*s)-2*(f*s)≤0)]
  linarith
#print axioms answer
end LeanMathProofs.Range0751_0800.N0783
