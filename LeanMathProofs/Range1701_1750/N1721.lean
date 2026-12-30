import Mathlib.Tactic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Guts Round Q12.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=3
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=8
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1721

noncomputable def log10 (x : ℝ) := Real.log x/Real.log 10
theorem constant_product (a b c d : ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d)
    (hac:a*c=100) (hbd:b*d=101) :
    a ^ log10 b * b ^ log10 c * c ^ log10 d * d ^ log10 a = 10201 := by
  have hl : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h1 : Real.log a + Real.log c = 2*Real.log 10 := by
    rw [← Real.log_mul ha.ne' hc.ne',hac]
    rw [show (100:ℝ)=(10:ℝ)^2 by norm_num,Real.log_pow]
    norm_num
  have h2 : Real.log b + Real.log d = Real.log 101 := by rw [← Real.log_mul hb.ne' hd.ne',hbd]
  apply Real.log_injOn_pos
  · apply Set.mem_Ioi.mpr
    positivity
  · exact Set.mem_Ioi.mpr (by norm_num)
  · repeat rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_rpow ha,Real.log_rpow hb,Real.log_rpow hc,Real.log_rpow hd]
    rw [show (10201:ℝ)=(101:ℝ)^2 by norm_num,Real.log_pow]
    unfold log10
    field_simp [hl]
    nlinarith [show (Real.log a+Real.log c)*(Real.log b+Real.log d)=2*Real.log 10*Real.log 101 by rw [h1,h2]]
theorem feasible : ∃ a b c d : ℝ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a*c=100 ∧ b*d=101 := by
  exact ⟨1,1,100,101,by norm_num⟩
#print axioms constant_product
#print axioms feasible
end LeanMathProofs.Range1701_1750.N1721
