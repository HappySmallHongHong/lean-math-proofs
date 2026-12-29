import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! CEMC 2023 Hypatia Q2(c).
A=(0,0), B=(0,2), C=(15,2), D=(15,0), P=(p,2), R=(r,0).
S=(p*s,2*s) is on AP and BR; Q=(15+(p−15)*q,2*q) is on DP and RC.
Fractions s,q∈[0,1] express position on opposite-side chords.
Shoelace formula gives area PQRS; four shaded triangles use horizontal bases.
-/
namespace LeanMathProofs.Range0751_0800.N0784
noncomputable def areaPQRS (p r s q : ℝ) : ℝ :=
  |p*(2*q)-2*(15+(p-15)*q) - (2*q)*r + r*(2*s) +
    (p*s)*2-(2*s)*p|/2
noncomputable def shaded (p r s q : ℝ) : ℝ :=
  r*s+(15-r)*q+p*(1-s)+(15-p)*(1-q)

theorem answer (p r s q : ℝ) (hr0 : 0≤r) (hr15 : r≤15)
    (hs1 : s≤1) (hq1 : q≤1)
    (hs : (p+r)*s=r) (hq : (30-p-r)*q=15-r)
    (harea : areaPQRS p r s q=6) : shaded p r s q=18 := by
  unfold areaPQRS at harea
  have hraw : p*(2*q)-2*(15+(p-15)*q) - (2*q)*r + r*(2*s) +
      (p*s)*2-(2*s)*p = 2*(r*s+(15-r)*q-15) := by ring
  rw [hraw,abs_of_nonpos] at harea
  · unfold shaded
    nlinarith
  · nlinarith [mul_nonneg hr0 (show 0≤1-s by linarith),
      mul_nonneg (show 0≤15-r by linarith) (show 0≤1-q by linarith)]
#print axioms answer
end LeanMathProofs.Range0751_0800.N0784
