import Mathlib
/- BartelsRankSuccessiveRatio — CRAN randtests bartels.rank.test R lines31–37, successive squared rank differences over centered rank squares
Four distinct ranks, exact permutation extrema numerator3 and17, denominator5 and standardized range3/5–17/5, actual extrema. No p-value.
https://raw.githubusercontent.com/cran/randtests/master/R/bartels.rank.test.R -/
namespace LeanMathProofs.Range1951_2000.N2000
def num (a b c d : Fin 4) : ℕ := ((a.val:ℤ)-b.val).natAbs^2+((b.val:ℤ)-c.val).natAbs^2+((c.val:ℤ)-d.val).natAbs^2
def valid (a b c d : Fin 4) := a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d
theorem exact_bounds : ∀ a b c d : Fin 4, valid a b c d → 3≤num a b c d ∧ num a b c d≤17 := by
  unfold valid
  decide
theorem actual_extrema : num 0 1 2 3=3 ∧ num 1 3 0 2=17 := by decide
def ratio (n:ℕ) : ℚ := (n:ℚ)/5
theorem standardized_bounds (a b c d : Fin 4) (h:valid a b c d) :
    3/5≤ratio (num a b c d) ∧ ratio (num a b c d)≤17/5 := by
  rcases exact_bounds a b c d h with ⟨hl,hu⟩
  unfold ratio
  have l : (3:ℚ) ≤ (num a b c d:ℚ) := by exact_mod_cast hl
  have u : (num a b c d:ℚ) ≤ 17 := by exact_mod_cast hu
  constructor <;> linarith
theorem denominator : ((1:ℚ)-5/2)^2+(2-5/2)^2+(3-5/2)^2+(4-5/2)^2=5 := by norm_num
#print axioms exact_bounds
#print axioms actual_extrema
#print axioms standardized_bounds
#print axioms denominator
end LeanMathProofs.Range1951_2000.N2000
