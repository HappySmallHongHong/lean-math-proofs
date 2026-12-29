import Mathlib

namespace LeanMathProofs.Range1601_1650.N1608

/- Ceresuela et al., EJGTA14(2) (2026), Lemma 4.2. Evaluation of the
two-step noncommutative polynomial recurrence at commuting scalars yields
the first-order pair recurrence. The evaluated scalar recurrences are
hypotheses; no mixed-Moore-graph existence asserted. -/

theorem scalar_recurrence (r z : ℝ) (p q : ℕ → ℝ)
    (hp0 : p 0 = 0) (hq0 : q 0 = 1) (hp1 : p 1 = r) (hq1 : q 1 = z)
    (hp : ∀ n, p (n+2) = (p (n+1)+q (n+1))*r -
      (r-1)*p n-r*q n)
    (hq : ∀ n, q (n+2) = (p (n+1)+q (n+1))*z) :
    ∀ n, p (n+1) = (r-1)*p n+r*q n ∧ q (n+1)=z*p n+z*q n := by
  intro n
  induction n with
  | zero =>
    simp [hp0,hq0,hp1,hq1]
  | succ n ih =>
    constructor
    · have h := hp n
      change p (n+2) = (r-1)*p (n+1)+r*q (n+1)
      rw [h]
      linear_combination ih.1
    · have h := hq n
      change q (n+2) = z*p (n+1)+z*q (n+1)
      rw [h]
      ring

theorem total_first_order (r z p q : ℝ) :
    ((r-1)*p+r*q)+(z*p+z*q) = (r+z)*(p+q)-p := by ring

#print axioms scalar_recurrence
#print axioms total_first_order
end LeanMathProofs.Range1601_1650.N1608
