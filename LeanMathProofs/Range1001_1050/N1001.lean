import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! Eells and Fitelson, Symmetries and Asymmetries in Evidential Support,
https://fitelson.org/confirmation/symmetry.pdf §2. Four symmetry tests on
a numerical confirmation measure; Boolean hypotheses and evidence. -/
noncomputable section
namespace LeanMathProofs.Range1001_1050.N1001

structure Tests where
  c : Bool → Bool → ℝ
  hs : ∀ h e, c (!h) e = -c h e
  es : ∀ h e, c h (!e) = -c h e
  cs : ∀ h e, c h e = c e h

theorem totalSymmetry (T : Tests) (h e : Bool) :
    T.c (!h) (!e) = T.c h e := by
  rw [T.hs, T.es, neg_neg]

theorem oneParameter (T : Tests) (h e : Bool) :
    T.c h e = if h = e then T.c true true else -T.c true true := by
  cases h <;> cases e <;> simp
  · exact totalSymmetry T true true
  · exact T.hs true true
  · exact T.es true true

def model : Tests where
  c h e := if h = e then 1 else -1
  hs h e := by cases h <;> cases e <;> norm_num
  es h e := by cases h <;> cases e <;> norm_num
  cs h e := by cases h <;> cases e <;> norm_num

theorem modelNonzero : model.c true true = 1 := by rfl
#print axioms totalSymmetry
#print axioms oneParameter
#print axioms model
#print axioms modelNonzero
end LeanMathProofs.Range1001_1050.N1001
