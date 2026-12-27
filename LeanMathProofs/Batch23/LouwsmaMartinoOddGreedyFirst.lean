import Mathlib.Tactic

namespace Batch23.LouwsmaMartinoOddGreedyFirst
-- Louwsma & Martino, "Rational numbers with two-term odd greedy expansion", Lemma 2, p.3.
-- The defining inequality d ≤ n*x is equivalent, for positive ingredients, to 1/x ≤ n/d.
def first (n d x : ℤ) : Prop :=
  d ≤ n*x ∧ ∀ y : ℤ, 0 < y → y % 2 = 1 → d ≤ n*y → x ≤ y

theorem solution (n d x : ℤ) (hn : 0 < n) (hd : 0 < d) (_hx : 0 < x)
    (ho : x % 2 = 1) : first n d x ↔ 0 ≤ n*x-d ∧ n*x-d < 2*n := by
  unfold first
  constructor
  · rintro ⟨h, hmin⟩
    refine ⟨by linarith, ?_⟩
    by_contra hh
    have hl : d ≤ n*(x-2) := by linarith
    have hp : 0 < x-2 := by
      by_contra hh
      have hn' := mul_nonpos_of_nonneg_of_nonpos hn.le (le_of_not_gt hh)
      linarith
    have ho' : (x-2)%2=1 := by omega
    have := hmin _ hp ho' hl
    omega
  · rintro ⟨hl, hr⟩
    refine ⟨by linarith, ?_⟩
    intro y hy hoy hy'
    by_contra hxy
    have hh : y ≤ x-2 := by omega
    have hm := mul_le_mul_of_nonneg_left hh hn.le
    linarith
#print axioms solution
end Batch23.LouwsmaMartinoOddGreedyFirst
