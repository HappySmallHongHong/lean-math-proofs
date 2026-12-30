import Mathlib

/- DunnSmythThreeBin — Dunn & Smyth 1996 author preprint §3 PDF p4, discrete CDF intervals and uniform randomization
Three positive atom probabilities; conditional uniform-CDF pieces mixed by masses equal uniform CDF on [0,1], explicit clipping, unequal probabilities witness. Before inverse normal quantile; no random-variable sampling library claim.
https://gksmyth.github.io/pubs/residual.pdf -/

namespace LeanMathProofs.Range1751_1800.N1752
noncomputable section
-- Randomized PIT before inverse normal quantile; finite three-category model.
def intervalCDF (a b t : ℝ) := max 0 (min 1 ((t-a)/(b-a)))
def mixture (p q t : ℝ) :=
 p*intervalCDF 0 p t+q*intervalCDF p (p+q) t+(1-p-q)*intervalCDF (p+q) 1 t
theorem randomized_uniform (p q t : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : p+q<1)
 (ht : 0 ≤ t) (ht1 : t ≤ 1) : mixture p q t=t := by
  have hn : 0 < 1-(p+q) := by linarith
  unfold mixture intervalCDF
  by_cases h : t≤p
  · rw [min_eq_right (show (t-0)/(p-0)≤1 by apply (div_le_iff₀ (by linarith)).2; linarith)]
    rw [max_eq_right (by apply div_nonneg; linarith; linarith : 0≤(t-0)/(p-0))]
    rw [min_eq_right (show (t-p)/(p+q-p)≤1 by apply (div_le_iff₀ (by linarith)).2; linarith)]
    rw [max_eq_left (show (t-p)/(p+q-p)≤0 by apply div_nonpos_of_nonpos_of_nonneg; linarith; linarith)]
    rw [min_eq_right (show (t-(p+q))/(1-(p+q))≤1 by apply (div_le_iff₀ hn).2; linarith)]
    rw [max_eq_left (show (t-(p+q))/(1-(p+q))≤0 by exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hn))]
    field_simp
  · rw [min_eq_left (show 1≤(t-0)/(p-0) by apply (le_div_iff₀ (by linarith)).2; linarith),max_eq_right (by norm_num : (0:ℝ)≤1)]
    by_cases h2 : t≤p+q
    · rw [min_eq_right (show (t-p)/(p+q-p)≤1 by apply (div_le_iff₀ (by linarith)).2; linarith)]
      rw [max_eq_right (show 0≤(t-p)/(p+q-p) by apply div_nonneg; linarith; linarith)]
      rw [min_eq_right (show (t-(p+q))/(1-(p+q))≤1 by apply (div_le_iff₀ hn).2; linarith)]
      rw [max_eq_left (show (t-(p+q))/(1-(p+q))≤0 by exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hn))]
      have he : p+q-p=q := by ring
      rw [he]; field_simp
    · rw [min_eq_left (show 1≤(t-p)/(p+q-p) by apply (le_div_iff₀ (by linarith)).2; linarith),max_eq_right (by norm_num : (0:ℝ)≤1)]
      rw [min_eq_right (show (t-(p+q))/(1-(p+q))≤1 by apply (div_le_iff₀ hn).2; linarith)]
      rw [max_eq_right (show 0≤(t-(p+q))/(1-(p+q)) by exact div_nonneg (by linarith) (le_of_lt hn))]
      have he : 1-p-q=1-(p+q) := by ring
      rw [he]; field_simp
theorem nondegenerate_witness : mixture (1/4) (1/3) (1/2)=1/2 := by norm_num [mixture,intervalCDF,max_def,min_def]
#print axioms randomized_uniform
#print axioms nondegenerate_witness
end
end LeanMathProofs.Range1751_1800.N1752
