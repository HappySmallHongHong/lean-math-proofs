import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
/-! CEMC Hypatia 2015 Q3(c). Distinct intersections are indexed
by unordered pairs of segments and endpoints by the two ends per segment.
The doubled count therefore equals n(n-1)+4n. -/
namespace LeanMathProofs.Range0951_1000.N0961
theorem answer (n t : ℕ) (_hn : 0<n) (h : 2*t=n*(n+3)) :
    t=2015 ↔ n=62 := by
  constructor
  · intro ht
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hh : n≤61 := by omega
      have hmono : n*(n+3)≤61*(61+3) := Nat.mul_le_mul hh (by omega)
      omega
    · have hh : 63≤n := by omega
      have hmono : 63*(63+3)≤n*(n+3) := Nat.mul_le_mul hh (by omega)
      omega
  · intro ht
    subst n
    omega
def T (n : ℕ) := n.choose 2 + 2*n
theorem doubled_count (n : ℕ) (_hn:0<n) : 2*T n=n*(n+3) := by
  have h : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ)-1)/2 := Nat.cast_choose_two ℝ n
  have hr : (2 : ℝ) * (T n : ℝ) = (n : ℝ)*((n : ℝ)+3) := by
    unfold T
    push_cast
    linarith
  exact_mod_cast hr
theorem answer_count (n : ℕ) (hn:0<n) : T n=2015 ↔ n=62 :=
  answer n (T n) hn (doubled_count n hn)
#print axioms answer
#print axioms doubled_count
#print axioms answer_count
end LeanMathProofs.Range0951_1000.N0961
