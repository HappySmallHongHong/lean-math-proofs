import Mathlib

/- FelzenszwalbHuttenlocherPath — Felzenszwalb Huttenlocher 2004 §2 Eqs1–5 and sorted-edge algorithm
Abstract three-node weighted path and internal MST edge threshold; exact second merge criterion and counterexample to individual-edge threshold. No operational segmentation.
https://www.cs.cornell.edu/~dph/papers/seg-ijcv.pdf -/
namespace LeanMathProofs.Range1901_1950.N1942
def test (a b K : ℝ) := b ≤ min (a+K/2) K
theorem merge_threshold (a b K : ℝ) (h : a ≤ b) :
    (a ≤ K ∧ test a b K) ↔ max b (2*(b-a)) ≤ K := by
  unfold test
  rw [le_min_iff,max_le_iff]
  constructor
  · rintro ⟨_,h1,h2⟩
    exact ⟨h2,by linarith⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h.trans h1,by linarith,h1⟩
theorem actual_path :
    (1:ℝ) ≤ 3 ∧ (3:ℝ) ≤ 3 ∧ ¬ test 1 3 3 ∧ test 1 3 4 := by norm_num [test,le_min_iff]
theorem component_internal (a b : ℝ) (h : a ≤ b) : max a b=b := max_eq_right h
#print axioms merge_threshold
#print axioms actual_path
#print axioms component_internal
end LeanMathProofs.Range1901_1950.N1942
