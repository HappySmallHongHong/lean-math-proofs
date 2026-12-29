import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fields and Ok, The Meaning and Measurement of Income Mobility,
https://ecommons.cornell.edu/server/api/core/bitstreams/360821fb-1630-4dee-b78d-c60f83855ff6/content
Axiom 2.7: individualistic contribution. Two-person slice, nonnegative incomes;
individual symmetry is explicit, and zero mobility at no movement follows
from the source normalization under homogeneity. -/
noncomputable section
namespace LeanMathProofs.Range1001_1050.N1003

structure Contribution where
  d : ℝ → ℝ → ℝ → ℝ → ℝ
  idle : ∀ a b, 0 ≤ a → 0 ≤ b → d a b a b=0
  symm : ∀ a b c e, d a b c e=d b a e c
  independent : ∀ a b c e b' e', 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e →
    0 ≤ b' → 0 ≤ e' →
    d a b c e-d a b a e=d a b' c e'-d a b' a e'

theorem additive (D : Contribution) (a b c e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    D.d a b c e = D.d a 0 c 0 + D.d b 0 e 0 := by
  have h := D.independent a b c e 0 0 ha hb hc he (by norm_num) (by norm_num)
  rw [D.idle a 0 ha (by norm_num)] at h
  have k := D.independent b a e a 0 0 hb ha he ha (by norm_num) (by norm_num)
  rw [D.idle b 0 hb (by norm_num), D.idle b a hb ha] at k
  rw [← D.symm a b a e] at k
  linarith

def model : Contribution where
  d a b c e := |c-a|+|e-b|
  idle := by intros; simp
  symm := by intros; ring
  independent := by intros; simp

theorem modelExample : model.d 1 2 4 1 = 4 := by norm_num [model]
#print axioms additive
#print axioms model
#print axioms modelExample
end LeanMathProofs.Range1001_1050.N1003
