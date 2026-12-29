import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Euclid 2019 Q10(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019EuclidContest.html
p_i and q_i are the independent probability distributions of two six-digit
machines. S(2)=p1*q1, S(12)=p6*q6, S(7)=∑ p_i*q_(7-i).
If S(2)=S(12)=S(7)/2 with S(7)>0, the extreme probabilities match.
The nonnegativity domain is sufficient; normalization to sum one is unnecessary.
-/
namespace LeanMathProofs.Range0101_0150.N0107
theorem matching_extreme_probabilities
    (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : ℝ)
    (hp1 : 0≤p1) (hp2 : 0≤p2) (hp3 : 0≤p3)
    (hp4 : 0≤p4) (hp5 : 0≤p5) (_hp6 : 0≤p6)
    (_hq1 : 0≤q1) (hq2 : 0≤q2) (hq3 : 0≤q3)
    (hq4 : 0≤q4) (hq5 : 0≤q5) (hq6 : 0≤q6)
    (hpos : 0 < p1*q6+p2*q5+p3*q4+p4*q3+p5*q2+p6*q1)
    (h2 : 2*(p1*q1)=p1*q6+p2*q5+p3*q4+p4*q3+p5*q2+p6*q1)
    (h12 : 2*(p6*q6)=p1*q6+p2*q5+p3*q4+p4*q3+p5*q2+p6*q1) :
    p1=p6 ∧ q1=q6 := by
  have he : p1*q1=p6*q6 := by linarith
  have hp : 0 < p1*q1 := by linarith
  have hq : 0 < p6*q6 := by linarith
  have hp1' : 0<p1 := by
    by_contra hn
    have hz : p1=0 := le_antisymm (le_of_not_gt hn) hp1
    rw [hz,zero_mul] at hp
    exact (lt_irrefl 0) hp
  have hq6' : 0<q6 := by
    by_contra hn
    have hz : q6=0 := le_antisymm (le_of_not_gt hn) hq6
    rw [hz,mul_zero] at hq
    exact (lt_irrefl 0) hq
  have hcross : p1*q6+p6*q1 ≤ 2*(p6*q6) := by
    linarith [mul_nonneg hp2 hq5,mul_nonneg hp3 hq4,
      mul_nonneg hp4 hq3,mul_nonneg hp5 hq2]
  have hmul := mul_nonpos_of_nonneg_of_nonpos hp1
    (sub_nonpos.mpr hcross)
  have hid : p1*(p1*q6+p6*q1-2*(p6*q6)) = q6*(p1-p6)^2 := by
    calc
      _ = p1^2*q6 + p6*(p1*q1) - 2*p1*p6*q6 := by ring
      _ = _ := by rw [he]; ring
  rw [hid] at hmul
  have hpsame : p1=p6 := by
    by_contra hn
    have hs : 0<(p1-p6)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    exact (not_lt_of_ge hmul) (mul_pos hq6' hs)
  refine ⟨hpsame, ?_⟩
  rw [← hpsame] at he
  exact mul_left_cancel₀ (ne_of_gt hp1') he
#print axioms matching_extreme_probabilities
end LeanMathProofs.Range0101_0150.N0107
