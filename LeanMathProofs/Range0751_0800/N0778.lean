import Mathlib.Tactic
/- Goswami–Páles, JMI 17 (2023), Theorem 2.8 pp.463–464,
   https://files.ele-math.com/articles/jmi-17-31.pdf#page=5.
   Increasing nonnegative sublinear postcomposition transforms the error function. -/
namespace LeanMathProofs.Range0751_0800.N0778
def AC (I:Set ℝ) (f φ:ℝ→ℝ) := ∀ x∈I,∀ y∈I,∀ t:ℝ,0≤t→t≤1→
    f (t*x+(1-t)*y)≤t*(f x+φ ((1-t)*|x-y|))+(1-t)*(f y+φ (t*|x-y|))
theorem solution (I:Set ℝ) (f φ g:ℝ→ℝ) (hf:AC I f φ)
    (hg:Monotone g) (hadd:∀ a b:ℝ,g (a+b)≤g a+g b)
    (hmul:∀ (t a:ℝ),0≤t→g (t*a)≤t*g a) :
    AC I (g∘f) (g∘φ) := by
  intro x hx y hy t ht ht'
  have A := hg (hf x hx y hy t ht ht')
  have B := hadd (t*(f x+φ ((1-t)*|x-y|))) ((1-t)*(f y+φ (t*|x-y|)))
  have C := hmul t (f x+φ ((1-t)*|x-y|)) ht
  have D := hmul (1-t) (f y+φ (t*|x-y|)) (sub_nonneg.mpr ht')
  have E := mul_le_mul_of_nonneg_left (hadd (f x) (φ ((1-t)*|x-y|))) ht
  have F := mul_le_mul_of_nonneg_left (hadd (f y) (φ (t*|x-y|))) (sub_nonneg.mpr ht')
  simp only [Function.comp_apply]
  linarith
#print axioms solution
end LeanMathProofs.Range0751_0800.N0778
