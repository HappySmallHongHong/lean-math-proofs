import Mathlib

/- HiguchiArithmeticLengths — AntroPy higuchi_fd Notes formula N_m floor, L_m(k), L(k)
Finite arithmetic increments, normalized subseries length formula for positive count and step, positive floor under sufficient sample count, log length relation, numeric scales; no real fractal inference.
https://raphaelvallat.com/antropy/generated/antropy.higuchi_fd.html -/
namespace LeanMathProofs.Range1951_2000.N1955
noncomputable def x (a b : ℝ) (j : ℕ) := a+b*j
theorem increment (a b : ℝ) (j k : ℕ) :
    |x a b (j+k)-x a b j|=(k:ℝ)*|b| := by
  rw [show x a b (j+k)-x a b j=(k:ℝ)*b by unfold x; push_cast; ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ))]
theorem normalized (a b : ℝ) (N k m q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    (N-1:ℝ)* (∑ i ∈ Finset.range q, |x a b (m+(i+1)*k)-x a b (m+i*k)|)/((k:ℝ)^2*q)=(N-1:ℝ)*|b|/k := by
  have hsum : (∑ i ∈ Finset.range q, |x a b (m+(i+1)*k)-x a b (m+i*k)|)=q*((k:ℝ)*|b|) := by
    calc
      _ = ∑ _i ∈ Finset.range q, (k:ℝ)*|b| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show m+(i+1)*k=m+i*k+k by ring,increment]
      _ = _ := by simp
  rw [hsum]
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have hq' : (q:ℝ) ≠ 0 := by positivity
  field_simp
  ring
theorem log_relation (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    Real.log (c/k)=Real.log c-Real.log k := Real.log_div hc.ne' hk.ne'
theorem actual_lengths : (8-1:ℝ)/1=7 ∧ (8-1:ℝ)/2=7/2 ∧ (8-1:ℝ)/4=7/4 := by norm_num
theorem positive_floor (N m k : ℕ) (hk : 0 < k) (hN : 2*k ≤ N) (hm : m ≤ k) :
    0 < (N-m)/k := by
  have h : k ≤ N-m := by omega
  exact Nat.div_pos h hk
#print axioms positive_floor
#print axioms increment
#print axioms normalized
#print axioms log_relation
#print axioms actual_lengths
end LeanMathProofs.Range1951_2000.N1955
