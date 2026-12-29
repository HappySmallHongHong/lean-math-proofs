import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
/- J. Pečarić and R. Rajić, MIA 10 (2007), Thm 2.1, pp.462,
   https://files.ele-math.com/articles/mia-10-44.pdf#page=2.
   Reproduced as Rajić, JMI 3 (2009), Theorem 3.3 Eqs.(11),(12).
   For every distinguished index, both bounds; finite min/max equivalent. -/
namespace LeanMathProofs.Range0751_0800.N0792
open Finset
open scoped BigOperators
theorem solution {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x:ι→E) (hx:∀ i,x i≠0) (k:ι) :
    let S := ∑ i,x i
    let T := ∑ i, ‖x i‖⁻¹ • x i
    let D := ∑ i, |‖x i‖-‖x k‖|
    (‖S‖-D)/‖x k‖ ≤ ‖T‖ ∧ ‖T‖≤(‖S‖+D)/‖x k‖ := by
  dsimp
  let S := ∑ i,x i
  let T := ∑ i, ‖x i‖⁻¹ • x i
  let D := ∑ i, |‖x i‖-‖x k‖|
  have hpos (i:ι) : 0<‖x i‖ := norm_pos_iff.mpr (hx i)
  have e : ‖x k‖ • T-S=∑ i, (‖x k‖/‖x i‖-1) • x i := by
    dsimp [S,T]
    rw [Finset.smul_sum,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [smul_smul,sub_smul,one_smul,div_eq_mul_inv]
  have hterm (i:ι) : ‖(‖x k‖/‖x i‖-1) • x i‖=|‖x i‖-‖x k‖| := by
    rw [norm_smul,Real.norm_eq_abs,show ‖x k‖/‖x i‖-1=(‖x k‖-‖x i‖)/‖x i‖ by field_simp [(hpos i).ne'],abs_div,abs_of_nonneg (norm_nonneg _),div_mul_cancel₀ _ (hpos i).ne',abs_sub_comm]
  have hD : ‖‖x k‖ • T-S‖≤D := by
    rw [e]
    apply (norm_sum_le _ _).trans
    simp [D,hterm]
  have H := (abs_norm_sub_norm_le (‖x k‖ • T) S).trans hD
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at H
  obtain ⟨H1,H2⟩ := abs_le.mp H
  change (‖S‖-D)/‖x k‖≤‖T‖ ∧ ‖T‖≤(‖S‖+D)/‖x k‖
  constructor
  · apply (div_le_iff₀ (hpos k)).mpr; linarith
  · apply (le_div_iff₀ (hpos k)).mpr; linarith
#print axioms solution
end LeanMathProofs.Range0751_0800.N0792
