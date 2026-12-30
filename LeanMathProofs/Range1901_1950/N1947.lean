import Mathlib

/- TraagConstantPottsMerge — Traag Van Dooren Nesterov 2011 Eqs5–6 and local split-density threshold
Ordered-pair constant-Potts local merge delta from edge count and community sizes, outside terms cancel, exact favorable threshold and contrasting one-edge size examples.
https://arxiv.org/pdf/1104.3083 -/
namespace LeanMathProofs.Range1901_1950.N1947
def H (e n : ℝ) (g : ℝ) := -(2*e-g*n^2)
theorem cross_delta (a b e m n g outside : ℝ) :
    (H (a+b+e) (m+n) g+outside)-(H a m g+H b n g+outside)= -2*(e-g*m*n) := by
  unfold H
  ring
theorem threshold (a b e m n g : ℝ) :
    H (a+b+e) (m+n) g < H a m g+H b n g ↔ g*m*n < e := by
  have h := cross_delta a b e m n g 0
  constructor <;> intro h1 <;> linarith
theorem witness_one_edge : H 1 3 (1/3) < H 0 1 (1/3)+H 0 2 (1/3) ∧
    H 0 2 (1/3)+H 0 2 (1/3) < H 1 4 (1/3) := by norm_num [H]
#print axioms cross_delta
#print axioms threshold
#print axioms witness_one_edge
end LeanMathProofs.Range1901_1950.N1947
