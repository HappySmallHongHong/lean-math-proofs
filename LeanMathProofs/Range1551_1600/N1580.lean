import Mathlib
namespace LeanMathProofs.Range1551_1600.N1580

-- Diewert translog exactness, two log-price coordinates.
-- This is an algebraic specialization: the assumed share formulas are the log-cost derivatives.
noncomputable def logCost (a b c d e f x y : ℝ) := a+b*x+c*y+(d*x^2+2*e*x*y+f*y^2)/2
def share1 (b d e x y : ℝ) := b+d*x+e*y
def share2 (c e f x y : ℝ) := c+e*x+f*y

noncomputable def logTornqvist (b c d e f x y X Y : ℝ) :=
  ((share1 b d e x y+share1 b d e X Y)/2)*(X-x)+
  ((share2 c e f x y+share2 c e f X Y)/2)*(Y-y)

theorem translogExact (a b c d e f x y X Y : ℝ) :
    logCost a b c d e f X Y-logCost a b c d e f x y = logTornqvist b c d e f x y X Y := by
  unfold logCost logTornqvist share1 share2
  ring

theorem timeReversal (b c d e f x y X Y : ℝ) :
    logTornqvist b c d e f X Y x y = -logTornqvist b c d e f x y X Y := by
  unfold logTornqvist share1 share2
  ring

theorem priceRatio (a b c d e f x y X Y : ℝ) :
    Real.exp (logTornqvist b c d e f x y X Y) =
      Real.exp (logCost a b c d e f X Y)/Real.exp (logCost a b c d e f x y) := by
  rw [← translogExact a b c d e f x y X Y,Real.exp_sub]

theorem homogeneousShares (b c d e f x y : ℝ)
    (hbc:b+c=1) (hde:d+e=0) (hef:e+f=0) :
    share1 b d e x y+share2 c e f x y=1 := by
  unfold share1 share2
  linear_combination hbc+x*hde+y*hef

#print axioms translogExact
#print axioms timeReversal
#print axioms priceRatio
#print axioms homogeneousShares
end LeanMathProofs.Range1551_1600.N1580
