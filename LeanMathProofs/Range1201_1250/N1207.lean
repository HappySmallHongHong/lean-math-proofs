import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Mantel–Haenszel stratified odds-ratio estimator, 1959; explicit
cell-frequency expression as in "The Mantel-Haenszel Procedure Revisited",
PLOS ONE 8 (2013), e58327, Eq. (1). Two strata, all cells positive.
A common odds ratio is recovered exactly; heterogeneity yields weighted
bounds. This is not the one-table Edwards odds-association index. -/
namespace LeanMathProofs.Range1201_1250.N1207
noncomputable section
structure Table where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
def total (t : Table) := t.a+t.b+t.c+t.d
def num (t : Table) := t.a*t.d/total t
def den (t : Table) := t.b*t.c/total t
def odds (t : Table) := num t / den t
def pooled (x y : Table) := (num x+num y)/(den x+den y)

theorem den_pos (t : Table) : 0 < den t := by
  unfold den total
  exact div_pos (mul_pos t.hb t.hc) (by linarith [t.ha,t.hb,t.hc,t.hd])

theorem common_recovered (x y : Table) (h : odds x = odds y) :
    pooled x y = odds x := by
  have hx := den_pos x
  have hy := den_pos y
  unfold odds at h ⊢
  unfold pooled
  apply (div_eq_div_iff (ne_of_gt (add_pos hx hy)) (ne_of_gt hx)).mpr
  have he := (div_eq_div_iff (ne_of_gt hx) (ne_of_gt hy)).mp h
  nlinarith

theorem between_strata (x y : Table) (h : odds x ≤ odds y) :
    odds x ≤ pooled x y ∧ pooled x y ≤ odds y := by
  have hx := den_pos x
  have hy := den_pos y
  unfold odds at h ⊢
  unfold pooled
  have he := (div_le_div_iff₀ hx hy).mp h
  constructor
  · apply (div_le_div_iff₀ hx (add_pos hx hy)).mpr
    nlinarith
  · apply (div_le_div_iff₀ (add_pos hx hy) hy).mpr
    nlinarith

def x : Table := ⟨2,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def y : Table := ⟨4,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem model_between : odds x < pooled x y ∧ pooled x y < odds y := by
  norm_num [odds,pooled,num,den,total,x,y]

#print axioms den_pos
#print axioms common_recovered
#print axioms between_strata
#print axioms model_between
end
end LeanMathProofs.Range1201_1250.N1207
