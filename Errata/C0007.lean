import Mathlib
namespace LeanMathProofs.Corrections.C0007
-- Separate non-counted source observation. DML18 (2026), pp30–31,
-- Eq. (11) and Remark 3.1. The recurrence determines W(4)=20, not 16.
theorem width_four (W : ℕ → ℚ) (h0 : W 1=0)
    (hrec : ∀ n : ℕ, 1 ≤ n → W (n+1) =
      (n+1 : ℚ)*W n + ((n+1).factorial : ℚ)*((n:ℚ)-1)/(n+1)) :
    W 4=20 := by
  have h2 := hrec 1 (by decide)
  have h3 := hrec 2 (by decide)
  have h4 := hrec 3 (by decide)
  norm_num [h0] at h2 h3 h4
  linarith

def maxHeight (p : List ℕ) : ℕ := p.foldl max 0
def width (p : List ℕ) : ℕ :=
  ((List.range p.length).filter fun i =>
    maxHeight (p.take i) > p[i]! && maxHeight (p.drop (i+1)) > p[i]!).length
def waterCapacity (p : List ℕ) : ℕ :=
  ((List.range p.length).map fun i =>
    min (maxHeight (p.take i)) (maxHeight (p.drop (i+1))) - p[i]!).sum
theorem direct_width : (([[1,2,3,4],[1,2,4,3],[1,3,2,4],[1,3,4,2],[1,4,2,3],[1,4,3,2],[2,1,3,4],[2,1,4,3],[2,3,1,4],[2,3,4,1],[2,4,1,3],[2,4,3,1],[3,1,2,4],[3,1,4,2],[3,2,1,4],[3,2,4,1],[3,4,1,2],[3,4,2,1],[4,1,2,3],[4,1,3,2],[4,2,1,3],[4,2,3,1],[4,3,1,2],[4,3,2,1]] : List (List ℕ)).map width).sum=20 := by decide
theorem direct_capacity : (([[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]] : List (List ℕ)).map
    (fun p => waterCapacity (4::p))).sum=10 := by decide
#print axioms width_four
#print axioms direct_width
#print axioms direct_capacity
end LeanMathProofs.Corrections.C0007
