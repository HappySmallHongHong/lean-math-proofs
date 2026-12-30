import Mathlib

/- ManifoldTrustworthinessRankPenalty — scikit-learn manifold.trustworthiness Notes/definition k<n/2
Actual three four-point real-line coordinate lists represented by integers, distinct distances, nearest-label mistake equality but rank-intrusion penalty difference and asymmetry; score bound for finite rank totals.
https://scikit-learn.org/stable/modules/generated/sklearn.manifold.trustworthiness.html -/
namespace LeanMathProofs.Range1901_1950.N1939
def rank (x : Fin 4 → ℤ) (i j : Fin 4) : ℕ :=
  (Finset.univ.filter fun k => k ≠ i ∧ |x k-x i| ≤ |x j-x i|).card
def penalty (x y : Fin 4 → ℤ) : ℕ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i ≠ j ∧ rank y i j=1 then rank x i j-1 else 0
def mistakes (x y : Fin 4 → ℤ) : ℕ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i ≠ j ∧ rank y i j=1 ∧ rank x i j ≠ 1 then 1 else 0
def score (p : ℕ) : ℚ := 1-(p:ℚ)/8
def x : Fin 4 → ℤ := ![0,1,4,10]
def y : Fin 4 → ℤ := ![10,4,1,0]
def z : Fin 4 → ℤ := ![10,4,0,1]
theorem exact_no_ties : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    |x j-x i| ≠ |x k-x i| ∧ |y j-y i| ≠ |y k-y i| ∧ |z j-z i| ≠ |z k-z i| := by decide
theorem ranks : penalty x y=3 ∧ penalty x z=4 ∧ penalty z x=3 ∧ mistakes x y=2 ∧ mistakes x z=2 := by decide
theorem actual_scores : score (penalty x y)=5/8 ∧ score (penalty x z)=1/2 ∧ score (penalty z x)=5/8 := by
  have h := ranks
  rw [h.1,h.2.1,h.2.2.1]
  norm_num [score]
theorem bound (p : ℕ) (h : p ≤ 8) : 0 ≤ score p ∧ score p ≤ 1 := by
  unfold score
  have hp : (p:ℚ) ≤ 8 := by exact_mod_cast h
  constructor <;> linarith [show 0 ≤ (p:ℚ) by positivity]
#print axioms exact_no_ties
#print axioms ranks
#print axioms actual_scores
#print axioms bound
end LeanMathProofs.Range1901_1950.N1939
