import Mathlib
namespace LeanMathProofs.Range1651_1700.N1699
/- Rousseeuw and Croux (1993), Qn scale: kth unordered pairwise
absolute distance, with k=choose(floor(n/2)+1,2). Threshold-count
encoding of the kth statistic; no calibration constant asserted. -/
open Finset
noncomputable def below {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => p.1 < p.2 ∧ |x p.1-x p.2|≤t)
noncomputable def coincident {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => p.1<p.2 ∧ x p.1=x p.2)
def rank (n : ℕ) : ℕ := Nat.choose (n/2+1) 2

theorem threshold_affine {n : ℕ} (x : Fin n → ℝ) (a b t : ℝ) (ha : a≠0) :
    below (fun i => a*x i+b) (|a| * t) = below x t := by
  classical
  ext p
  simp only [below,mem_filter,mem_univ,true_and]
  rw [show a*x p.1+b-(a*x p.2+b)=a*(x p.1-x p.2) by ring,abs_mul]
  rw [mul_le_mul_left (abs_pos.mpr ha)]

theorem threshold_zero {n : ℕ} (x : Fin n → ℝ) :
    below x 0 = coincident x := by
  classical
  ext p
  simp [below,coincident,abs_nonpos_iff,sub_eq_zero]

theorem rank_threshold_affine {n : ℕ} (x : Fin n → ℝ) (a b t : ℝ) (ha : a≠0) :
    rank n ≤ (below (fun i => a*x i+b) (|a| * t)).card ↔
      rank n ≤ (below x t).card := by rw [threshold_affine x a b t ha]

theorem zero_threshold_rank {n : ℕ} (x : Fin n → ℝ) :
    rank n ≤ (below x 0).card ↔ rank n ≤ (coincident x).card := by rw [threshold_zero]

#print axioms threshold_affine
#print axioms threshold_zero
#print axioms rank_threshold_affine
#print axioms zero_threshold_rank
end LeanMathProofs.Range1651_1700.N1699
