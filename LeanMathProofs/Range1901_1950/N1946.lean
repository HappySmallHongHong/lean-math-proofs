import Mathlib

/- AdamicAdarResourceReversal — NetworkX adamic_adar_index formula and resource_allocation_index docs
Actual abstract disjoint complete bipartite components with common neighbor counts and degrees; logarithmic versus reciprocal-degree ranking reversal; no real networks or targeting.
https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.link_prediction.adamic_adar_index.html -/
namespace LeanMathProofs.Range1901_1950.N1946
def A (i j : Fin 13) := (i.val=0 ∧ (j.val=1 ∨ j.val=2)) ∨
  (j.val=0 ∧ (i.val=1 ∨ i.val=2)) ∨
  (3 ≤ i.val ∧ i.val < 6 ∧ 6 ≤ j.val) ∨
  (3 ≤ j.val ∧ j.val < 6 ∧ 6 ≤ i.val)
instance : DecidableRel A := fun i j => by unfold A; infer_instance
def common (i j : Fin 13) := Finset.univ.filter fun k => A i k ∧ A j k
def deg (i : Fin 13) := (Finset.univ.filter (A i)).card
theorem graph_counts : (common 1 2).card=1 ∧ (common 6 7).card=3 ∧
    (∀ i ∈ common 1 2, deg i=2) ∧ (∀ i ∈ common 6 7, deg i=7) ∧ ¬ A 1 2 ∧ ¬ A 6 7 := by decide
theorem ranking_reversal : 1/Real.log 2 < 3/Real.log 7 ∧ (3/7:ℝ) < 1/2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have h : Real.log 7 < Real.log (2^3) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  constructor
  · apply (div_lt_div_iff₀ h2 h7).2
    norm_num at h ⊢
    linarith
  · norm_num
#print axioms graph_counts
#print axioms ranking_reversal
end LeanMathProofs.Range1901_1950.N1946
