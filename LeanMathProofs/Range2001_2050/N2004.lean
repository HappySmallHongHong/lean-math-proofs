import Mathlib
/- MorrisElementaryEffects — SALib analyze/morris.py mu, mu_star and sample sigma computation lines259–263
Abstract two finite elementary effects from bilinear and additive functions, exact finite perturbation formula, absolute mean bound/cancellation and same mu-star but distinct mean and sample variance. No applied sensitivity claim.
https://raw.githubusercontent.com/SALib/SALib/main/src/SALib/analyze/morris.py -/
namespace LeanMathProofs.Range2001_2050.N2004
def effect (f:ℚ→ℚ→ℚ) (x y h:ℚ) := (f (x+h) y-f x y)/h
def mu (a b:ℚ) := (a+b)/2
def muStar (a b:ℚ) := (|a|+|b|)/2
def sampleVar (a b:ℚ) := (a-mu a b)^2+(b-mu a b)^2
theorem bilinear_effect (x y h:ℚ) (hh:h≠0) :
    effect (fun u v=>u*v) x y h=y := by unfold effect;field_simp;ring
theorem additive_effect (x y h:ℚ) (hh:h≠0) :
    effect (fun u _=>u) x y h=1 := by unfold effect;field_simp
theorem cancellation_bound (a b:ℚ) : |mu a b| ≤ muStar a b := by
  unfold mu muStar
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℚ)≤2)]
  linarith [abs_add_le a b]
theorem actual_equal_muStar_different_mu_sigma :
    mu (effect (fun u v=>u*v) 0 (-1) 1) (effect (fun u v=>u*v) 0 1 1)=0 ∧
    muStar (-1) 1=muStar 1 1 ∧ sampleVar (-1) 1=2 ∧ sampleVar 1 1=0 := by
  norm_num [effect,mu,muStar,sampleVar]
#print axioms bilinear_effect
#print axioms additive_effect
#print axioms cancellation_bound
#print axioms actual_equal_muStar_different_mu_sigma
end LeanMathProofs.Range2001_2050.N2004
