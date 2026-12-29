import Mathlib

namespace LeanMathProofs.Range1601_1650.N1606

/- Bateman et al., EJGTA14(2) (2026), Theorem 3.1, displayed polynomial
Q and derivative common-root argument, kappa=2 branch singled out in source.
Parametric eta>1 (real extension); common root iff eta=4 and lambda=3. -/

def q (eta x : ℝ) : ℝ := (eta-x)*(1-x)^2-eta

def qprime (eta x : ℝ) : ℝ := (1-x) * (3*x-2*eta-1)

theorem derivative_formula (eta x : ℝ) : HasDerivAt (q eta) (qprime eta x) x := by
  unfold q qprime
  convert (((hasDerivAt_const x eta).sub (hasDerivAt_id x)).mul
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow 2)).sub_const eta using 1
  simp [id]
  ring

theorem common_root_iff {eta x : ℝ} (he : 1 < eta) :
    q eta x = 0 ∧ qprime eta x = 0 ↔ eta = 4 ∧ x = 3 := by
  constructor
  · rintro ⟨hq, hd⟩
    unfold q at hq
    unfold qprime at hd
    rcases mul_eq_zero.mp hd with h | h
    · have hx : x = 1 := by linarith
      subst x
      nlinarith
    · have hx : x = (2*eta+1)/3 := by linarith
      rw [hx] at hq
      have hfact : (eta-4)*(2*eta+1)^2 = 0 := by
        nlinarith [hq]
      have hpos : 0 < (2*eta+1)^2 := by positivity
      have heq := (mul_eq_zero.mp hfact).resolve_right (ne_of_gt hpos)
      constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num [q,qprime]

theorem double_root_factor (x : ℝ) : q 4 x = -x*(x-3)^2 := by
  unfold q
  ring

#print axioms derivative_formula
#print axioms common_root_iff
#print axioms double_root_factor
end LeanMathProofs.Range1601_1650.N1606
