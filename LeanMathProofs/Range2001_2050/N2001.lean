import Mathlib
/- BuishandRangeOrder — CRAN trend br.test lines48–62 and114–117, adjusted partial range over sample sd and returned sqrt(n) normalization
Four abstract scalars, centered cumulative sums end at zero and shift invariant; same multiset order gives sample variance 4/3 but ranges 2 and 1. Squared unnormalized range/sd values 3 and 3/4; squared returned (range/sd)/sqrt(n) values 3/4 and 3/16 at n=4. No change-detection guarantee.
https://raw.githubusercontent.com/cran/trend/master/R/br.test.R -/
namespace LeanMathProofs.Range2001_2050.N2001
def avg (a b c d : ℚ) := (a+b+c+d)/4
def partials (a b c d : ℚ) : ℚ×ℚ×ℚ×ℚ :=
    let m:=avg a b c d
    (a-m,a+b-2*m,a+b+c-3*m,a+b+c+d-4*m)
def span (v : ℚ×ℚ×ℚ×ℚ) := max (max v.1 v.2.1) (max v.2.2.1 v.2.2.2) -
    min (min v.1 v.2.1) (min v.2.2.1 v.2.2.2)
def sampleVar (a b c d : ℚ) :=
    ((a-avg a b c d)^2+(b-avg a b c d)^2+(c-avg a b c d)^2+(d-avg a b c d)^2)/3
-- R^2 before the sample-size normalization at source line 117.
def squaredRange (a b c d : ℚ) := span (partials a b c d)^2/sampleVar a b c d
-- The source returns R / sqrt(n), therefore its square at n=4 is
-- range^2/(4*sample variance); nonconstant samples have positive variance.
def normalizedSquaredRange (a b c d : ℚ) := span (partials a b c d)^2/(4*sampleVar a b c d)
theorem centered_end (a b c d : ℚ) : (partials a b c d).2.2.2=0 := by
  unfold partials avg
  ring
theorem shift (a b c d t : ℚ) : partials (a+t) (b+t) (c+t) (d+t)=partials a b c d := by
  unfold partials avg
  apply Prod.ext
  · ring
  · apply Prod.ext
    · ring
    · apply Prod.ext <;> ring
theorem exact_order_contrast :
    (∀ a b c d : ℚ, normalizedSquaredRange a b c d=squaredRange a b c d/4) ∧
    sampleVar 0 0 2 2=4/3 ∧ sampleVar 0 2 0 2=4/3 ∧
    span (partials 0 0 2 2)=2 ∧ span (partials 0 2 0 2)=1 ∧
    squaredRange 0 0 2 2=3 ∧ squaredRange 0 2 0 2=3/4 ∧
    normalizedSquaredRange 0 0 2 2=3/4 ∧ normalizedSquaredRange 0 2 0 2=3/16 := by
  constructor
  · intro a b c d
    unfold normalizedSquaredRange squaredRange
    rw [div_div, mul_comm (4 : ℚ)]
  · norm_num [avg,partials,span,sampleVar,squaredRange,normalizedSquaredRange,max_def,min_def]
#print axioms centered_end
#print axioms shift
#print axioms exact_order_contrast
end LeanMathProofs.Range2001_2050.N2001
