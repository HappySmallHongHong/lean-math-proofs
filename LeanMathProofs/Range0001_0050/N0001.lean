import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section

/-!
# Austrian Mathematical Olympiad 2023, National Competition, preliminary round, problem 1
Proposed by Josef Greilhuber.
Source: https://oemo.at/OeMO/solutions/ZWF/2023
The radical inequality, exact equality condition, and infinitely many distinct equality quadruples.
-/

namespace LeanMathProofs.Range0001_0050.N0001

def P (a b c d : ℝ) : ℝ := (1-a)*(1-b)*(1-c)*(1-d)

def eqCases : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2.1 ∧ q.2.1 < 1 ∧
      0 < q.2.2.1 ∧ q.2.2.1 < 1 ∧ 0 < q.2.2.2 ∧ q.2.2.2 < 1 ∧
      q.1+q.2.1+q.2.2.1+q.2.2.2 = 2 ∧
      Real.sqrt (P q.1 q.2.1 q.2.2.1 q.2.2.2) =
        (q.1*q.2.2.1+q.2.1*q.2.2.2)/2}

theorem solution (a b c d : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hc1 : c < 1) (hd : 0 < d) (hd1 : d < 1)
    (hsum : a+b+c+d=2) :
    Real.sqrt (P a b c d) ≤ (a*c+b*d)/2 ∧
      (Real.sqrt (P a b c d) = (a*c+b*d)/2 ↔ a^2+c^2=b^2+d^2) := by
  have hP : 0 ≤ P a b c d := by
    unfold P
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le)
      (sub_nonneg.mpr hb1.le)) (sub_nonneg.mpr hc1.le)) (sub_nonneg.mpr hd1.le)
  have hr := Real.sq_sqrt hP
  have hr0 := Real.sqrt_nonneg (P a b c d)
  have hpos : 0 < (a*c+b*d)/2 := by positivity
  have hid : 16 * P a b c d = 4*(a*c+b*d)^2 - (a^2+c^2-b^2-d^2)^2 := by
    have hD : d = 2-a-b-c := by linarith
    rw [hD]
    unfold P
    ring
  have hle : Real.sqrt (P a b c d) ≤ (a*c+b*d)/2 := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn)
      (show 0 < Real.sqrt (P a b c d) + (a*c+b*d)/2 by linarith)
    nlinarith [sq_nonneg (a^2+c^2-b^2-d^2)]
  constructor
  · exact hle
  · constructor
    · intro he
      rw [he] at hr
      have hzero : (a^2+c^2-b^2-d^2)^2 = 0 := by nlinarith
      have hz : a^2+c^2-b^2-d^2=0 := pow_eq_zero hzero
      linarith
    · intro he
      have hzero : a^2+c^2-b^2-d^2 = 0 := by linarith
      rw [hzero] at hid
      have hfac : (Real.sqrt (P a b c d) - (a*c+b*d)/2) *
          (Real.sqrt (P a b c d) + (a*c+b*d)/2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hz | hz
      · linarith
      · linarith

private def t (n : ℕ) : ℝ := 1 / ((n : ℝ)+2)

private def family (n : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (t n, t n, 1-t n, 1-t n)

private theorem t_pos (n : ℕ) : 0 < t n := by
  unfold t
  positivity

private theorem t_lt_one (n : ℕ) : t n < 1 := by
  unfold t
  apply (div_lt_iff₀ (show 0 < (n:ℝ)+2 by positivity)).2
  have hn : 0 ≤ (n : ℝ) := by positivity
  linarith

private theorem family_injective : Function.Injective family := by
  intro n m h
  have h' : t n = t m := congrArg Prod.fst h
  unfold t at h'
  have hn : ((n : ℝ)+2) ≠ 0 := by positivity
  have hm : ((m : ℝ)+2) ≠ 0 := by positivity
  have hcross := (div_eq_div_iff hn hm).mp h'
  have hreal : (n : ℝ) = (m : ℝ) := by linarith
  exact_mod_cast hreal

theorem infinite_equality_cases : eqCases.Infinite := by
  apply (Set.infinite_range_of_injective family_injective).mono
  rintro q ⟨n,rfl⟩
  have hp := t_pos n
  have hl := t_lt_one n
  change 0 < t n ∧ t n < 1 ∧ 0 < t n ∧ t n < 1 ∧
    0 < 1-t n ∧ 1-t n < 1 ∧ 0 < 1-t n ∧ 1-t n < 1 ∧
    t n+t n+(1-t n)+(1-t n) = 2 ∧
    Real.sqrt (P (t n) (t n) (1-t n) (1-t n)) =
      (t n*(1-t n)+t n*(1-t n))/2
  refine ⟨hp, hl, hp, hl, by linarith, by linarith, by linarith, by linarith,
      by ring, ?_⟩
  exact (solution (t n) (t n) (1-t n) (1-t n) hp hl hp hl
    (by linarith) (by linarith) (by linarith) (by linarith) (by ring)).2.mpr rfl

#print axioms solution
#print axioms infinite_equality_cases

end LeanMathProofs.Range0001_0050.N0001
