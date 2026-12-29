import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
/-! Csató 2019, Axiomatizations of inconsistency indices for triads,
Axioms IIP / HTA / SI (the three symmetry/normalization axioms used in Lemma 1).
https://link.springer.com/article/10.1007/s10479-019-03312-0
Coordinates are logarithms of the positive comparisons 12, 13, 23,
so reciprocal becomes negation, and multiplying by k becomes adding log k.
We prove the normal-form reduction for precisely those three axioms;
we do not assert they characterize all numerical indices.
-/
namespace LeanMathProofs.Range0601_0650.N0618
structure Index where
  val : ℝ → ℝ → ℝ → ℝ
  invert : ∀ a b c, val (-a) (-b) (-c) = val a b c
  homogeneous : ∀ b c, val 0 b c = val 0 (b-c) 0
  scale : ∀ a b c k, val (a+k) (b+2*k) (c+k) = val a b c

theorem normal (I : Index) (a b c : ℝ) : I.val a b c = I.val 0 (b-a-c) 0 := by
  have h := (I.scale a b c (-a)).symm
  have ha : a + -a = 0 := by ring
  rw [ha, I.homogeneous] at h
  convert h using 1; ring

theorem symmetricResidual (I : Index) (a b c d e f : ℝ)
    (h : b-a-c = -(e-d-f)) : I.val a b c = I.val d e f := by
  rw [normal I a b c, normal I d e f, h]
  have hi := I.invert 0 (e-d-f) 0
  simpa using hi

noncomputable def model : Index where
  val a b c := |b-a-c|
  invert a b c := by
    rw [show -b - -a - -c = -(b-a-c) by ring, abs_neg]
  homogeneous b c := by simp
  scale a b c k := by congr 1; ring

theorem zeroExactly (a b c : ℝ) : model.val a b c = 0 ↔ b = a+c := by
  change |b-a-c| = 0 ↔ _
  rw [abs_eq_zero]
  constructor <;> intro h <;> linarith
#print axioms normal
#print axioms symmetricResidual
#print axioms model
#print axioms zeroExactly
end LeanMathProofs.Range0601_0650.N0618
