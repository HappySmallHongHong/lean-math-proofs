import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Echenique–Fryer, On the Measurement of Segregation,
§IV.B, Monotonicity, Homogeneity, Linearity, and Appendix theorem:
https://eml.berkeley.edu/~fechenique/published/echenique-fryer-qje.pdf#page=13
Connected two-agent same-group interaction component without loops:
off-diagonal weights a,b in (0,1]. Individual scores average to the group
score. The denominator in linearity is that group score. Monotonicity
and homogeneous normalization imply strict positivity of the score.
We derive the exact spectral radius sqrt(a*b), not the general theorem.
-/
namespace LeanMathProofs.Range0851_0900.N0859
def valid (a b : ℝ) : Prop := 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1
structure Index where
  score : ℝ → ℝ → ℝ
  individual0 : ℝ → ℝ → ℝ
  individual1 : ℝ → ℝ → ℝ
  average : ∀ a b, valid a b → individual0 a b + individual1 a b = 2 * score a b
  mono : ∀ a b c d, valid a b → valid c d → a ≤ c → b ≤ d → score a b ≤ score c d
  homogeneous : ∀ a, 0 < a → a ≤ 1 → score a a = a
  linear0 : ∀ a b, valid a b → individual0 a b = a * individual1 a b / score a b
  linear1 : ∀ a b, valid a b → individual1 a b = b * individual0 a b / score a b

theorem positive (I : Index) (a b : ℝ) (h : valid a b) : 0 < I.score a b := by
  let d := min a b
  have hd : 0 < d := lt_min h.1 h.2.2.1
  have hd1 : d ≤ 1 := le_trans (min_le_left _ _) h.2.1
  have hm := I.mono d d a b ⟨hd,hd1,hd,hd1⟩ h (min_le_left _ _) (min_le_right _ _)
  rw [I.homogeneous _ hd hd1] at hm
  exact lt_of_lt_of_le hd hm

theorem squared (I : Index) (a b : ℝ) (h : valid a b) : (I.score a b)^2 = a*b := by
  have hp := positive I a b h
  let s := I.score a b
  let x := I.individual0 a b
  let y := I.individual1 a b
  have hs : 0 < s := hp
  have hx : x*s = a*y := (eq_div_iff hs.ne').mp (I.linear0 _ _ h)
  have hy : y*s = b*x := (eq_div_iff hs.ne').mp (I.linear1 _ _ h)
  have ha : x+y = 2*s := I.average _ _ h
  have nx : x ≠ 0 := by
    intro h0
    have hy0 : y*s = 0 := by rw [hy,h0,mul_zero]
    have hy' := (mul_eq_zero.mp hy0).resolve_right hs.ne'
    linarith
  have hh : x*(s^2) = x*(a*b) := by
    calc
      x*(s^2) = (x*s)*s := by ring
      _ = (a*y)*s := by rw [hx]
      _ = a*(y*s) := by ring
      _ = a*(b*x) := by rw [hy]
      _ = x*(a*b) := by ring
  exact mul_left_cancel₀ nx hh

theorem uniqueScore (I : Index) (a b : ℝ) (h : valid a b) : I.score a b = Real.sqrt (a*b) := by
  have h1 := squared I a b h
  have h2 := positive I a b h
  have h3 := Real.sq_sqrt (mul_nonneg h.1.le h.2.2.1.le)
  have h4 := Real.sqrt_nonneg (a*b)
  nlinarith [sq_nonneg (I.score a b - Real.sqrt (a*b))] 

noncomputable def score (a b : ℝ) : ℝ := Real.sqrt (a*b)
noncomputable def x0 (a b : ℝ) : ℝ := 2*score a b*a/(a+score a b)
noncomputable def x1 (a b : ℝ) : ℝ := 2*score a b*score a b/(a+score a b)

noncomputable def model : Index where
  score := score
  individual0 := x0
  individual1 := x1
  average := by
    intro a b h
    have hs : 0 < score a b := Real.sqrt_pos.2 (mul_pos h.1 h.2.2.1)
    unfold x0 x1
    field_simp [(add_pos h.1 hs).ne']; ring
  mono := by
    intro a b c d h k hac hbd
    exact Real.sqrt_le_sqrt (mul_le_mul hac hbd h.2.2.1.le k.1.le)
  homogeneous := by
    intro a ha _
    simpa [score,sq] using Real.sqrt_sq ha.le
  linear0 := by
    intro a b h
    have hs : 0 < score a b := Real.sqrt_pos.2 (mul_pos h.1 h.2.2.1)
    unfold x0 x1
    field_simp [(add_pos h.1 hs).ne',hs.ne']; ring
  linear1 := by
    intro a b h
    have hs : 0 < score a b := Real.sqrt_pos.2 (mul_pos h.1 h.2.2.1)
    have hsq : score a b ^ 2 = a*b := Real.sq_sqrt (mul_nonneg h.1.le h.2.2.1.le)
    unfold x0 x1
    field_simp [(add_pos h.1 hs).ne',hs.ne']
    linear_combination (2*score a b*(a+score a b))*hsq

theorem concrete : model.score 1 (1/4) = 1/2 := by
  change Real.sqrt (1*(1/4)) = 1/2
  rw [show (1 : ℝ)*(1/4) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)]

#print axioms positive
#print axioms squared
#print axioms uniqueScore
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0851_0900.N0859
