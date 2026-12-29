import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Leinster & Cobbold, Ecology 93 (2012), 477–489, order-two diversity:
two species, symmetric similarity matrix with unit diagonal and off-diagonal
entry s in [0,1]. This is an exact two-species specialization. -/
namespace LeanMathProofs.Range1201_1250.N1204
noncomputable section
structure Community where
  p : ℝ
  s : ℝ
  p_nonneg : 0 ≤ p
  p_le : p ≤ 1
  s_nonneg : 0 ≤ s
  s_le : s ≤ 1

def concentration (p s : ℝ) : ℝ := p^2 + (1-p)^2 + 2*s*p*(1-p)
def diversity (p s : ℝ) : ℝ := 1 / concentration p s

theorem concentration_pos (c : Community) : 0 < concentration c.p c.s := by
  unfold concentration
  have hp : 0 ≤ 2*c.s*c.p*(1-c.p) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) c.s_nonneg) c.p_nonneg)
      (sub_nonneg.mpr c.p_le)
  nlinarith [sq_nonneg (c.p-(1-c.p)), sq_nonneg c.p, sq_nonneg (1-c.p)]

theorem balanced_optimal (c : Community) :
    diversity c.p c.s ≤ diversity (1/2) c.s := by
  have hc : 0 < concentration c.p c.s := concentration_pos c
  have hb : 0 < concentration (1/2) c.s := by
    unfold concentration
    nlinarith [c.s_nonneg]
  apply (div_le_div_iff₀ hc hb).mpr
  have h : 0 ≤ 2*(1-c.s)*(c.p-1/2)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr c.s_le)) (sq_nonneg _)
  unfold concentration
  nlinarith

theorem balanced_unique (c : Community) (hs : c.s < 1)
    (hEq : diversity c.p c.s = diversity (1/2) c.s) : c.p = 1/2 := by
  have hc : concentration c.p c.s ≠ 0 := ne_of_gt (concentration_pos c)
  have hb : concentration (1/2) c.s ≠ 0 := ne_of_gt (by
    unfold concentration
    nlinarith [c.s_nonneg])
  have h := (div_eq_div_iff hc hb).mp hEq
  have hd : 2*(1-c.s)*(c.p-1/2)^2 = 0 := by
    unfold concentration at h
    nlinarith
  have hh : (c.p-1/2)^2 = 0 := (mul_eq_zero.mp hd).resolve_left (mul_ne_zero (by norm_num) (ne_of_gt (sub_pos.mpr hs)))
  nlinarith [sq_nonneg (c.p-1/2)]

def model : Community := ⟨1/4,1/2,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem model_strict : diversity model.p model.s < diversity (1/2) model.s := by
  norm_num [model, diversity, concentration]

#print axioms concentration_pos
#print axioms balanced_optimal
#print axioms balanced_unique
#print axioms model_strict
end
end LeanMathProofs.Range1201_1250.N1204
