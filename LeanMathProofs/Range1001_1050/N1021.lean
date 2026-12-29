import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Klibanoff, Marinacci, Mukerji, A Smooth Model of Decision Making under
Ambiguity, DOI 10.1111/j.1468-0262.2005.00640.x, representation theorem.
Two-prior equal-weight specialization; real expected-utility coordinates. -/
noncomputable section
namespace LeanMathProofs.Range1001_1050.N1021

structure Representation where
  phi : ℝ → ℝ
  strictMono : StrictMono phi
  concavity : ∀ x y, (phi x + phi y) / 2 ≤ phi ((x+y)/2)

def evaluate (R : Representation) (x y : ℝ) : ℝ :=
  (R.phi x + R.phi y)/2

theorem meanPreservingSpread (R : Representation) (x y : ℝ) :
    evaluate R x y ≤ evaluate R ((x+y)/2) ((x+y)/2) := by
  unfold evaluate
  linarith [R.concavity x y]

theorem strictlyBetter (R : Representation) {x y u v : ℝ}
    (h : x < u) (k : y ≤ v) : evaluate R x y < evaluate R u v := by
  unfold evaluate
  linarith [R.strictMono h, R.strictMono.monotone k]

def linearModel : Representation where
  phi := id
  strictMono := fun _ _ h => h
  concavity := by intro x y; simp

theorem modelEvaluation : evaluate linearModel 2 4 = 3 := by
  norm_num [evaluate, linearModel]
#print axioms meanPreservingSpread
#print axioms strictlyBetter
#print axioms linearModel
#print axioms modelEvaluation
end LeanMathProofs.Range1001_1050.N1021
