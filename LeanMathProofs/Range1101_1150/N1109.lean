import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
/-! CMS COMC 2006 A7, exam p.2, official solution p.6.
https://cms.math.ca/wp-content/uploads/2024/06/comc2006-official-solutions-en.pdf#page=6
The repeating block 9D5 is encoded as its infinite geometric series. -/
namespace LeanMathProofs.Range1101_1150.N1109
open Filter
open scoped Topology
noncomputable def decimal (D:ℕ) : ℝ :=
    ∑' k:ℕ, ((905+10*(D:ℝ))/1000)*(1/1000:ℝ)^k
theorem decimal_value (D:ℕ) : decimal D=(905+10*(D:ℝ))/999 := by
  unfold decimal
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (by norm_num)]
  ring
theorem classification (n D:ℕ) (hn:0<n) (hD:D≤9) :
    (n:ℝ)/810=decimal D ↔ n=750 ∧ D=2 := by
  rw [decimal_value]
  constructor
  · intro h
    have hr : (999:ℝ)*n=810*(905+10*(D:ℝ)) := by linarith
    have hi : 999*n=810*(905+10*D) := by exact_mod_cast hr
    omega
  · rintro ⟨rfl,rfl⟩
    norm_num
#print axioms decimal_value
#print axioms classification
end LeanMathProofs.Range1101_1150.N1109
