import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Radulescu et al. (2012), Theorem 3.3, Lemmas 3.1 and 3.2.
https://files.ele-math.com/articles/mia-15-16.pdf#page=8 -/
namespace LeanMathProofs.Range0301_0350.N0312
private theorem pair4 (a b : ℝ) : 2*a*b*(a^2-b^2)≤a^4+b^4 := by
  have he : (a^4+b^4)^2-(2*a*b*(a^2-b^2))^2 = (a^2-b^2)^4+4*a^4*b^4 := by ring
  have hp : 0≤(a^2-b^2)^4+4*a^4*b^4 := by positivity
  have hr : 0≤a^4+b^4 := by positivity
  nlinarith
private theorem pair6 (a b : ℝ) : 2*a*b*(a^4-b^4)≤a^6+b^6 := by
  have he : (a^6+b^6)^2-(2*a*b*(a^4-b^4))^2=(a^2+b^2)^2*(a^4-3*a^2*b^2+b^4)^2 := by ring
  have hp : 0≤(a^2+b^2)^2*(a^4-3*a^2*b^2+b^4)^2 := by positivity
  have hr : 0≤a^6+b^6 := by positivity
  nlinarith
private theorem pow3 (x y z : ℝ) : 0≤x*(x+y)^3+y*(y+z)^3+z*(z+x)^3 := by
  let a := (y+z)/2
  let b := (x+z)/2
  let c := (x+y)/2
  have he : x*(x+y)^3+y*(y+z)^3+z*(z+x)^3 =
      8*(a^4+b^4+c^4-(a*b*(a^2-b^2)+b*c*(b^2-c^2)+c*a*(c^2-a^2))) := by dsimp [a,b,c]; ring
  rw [he]
  linarith [pair4 a b,pair4 b c,pair4 c a]
private theorem pow5 (x y z : ℝ) : 0≤x*(x+y)^5+y*(y+z)^5+z*(z+x)^5 := by
  let a := (y+z)/2
  let b := (x+z)/2
  let c := (x+y)/2
  have he : x*(x+y)^5+y*(y+z)^5+z*(z+x)^5 =
      32*(a^6+b^6+c^6-(a*b*(a^4-b^4)+b*c*(b^4-c^4)+c*a*(c^4-a^4))) := by dsimp [a,b,c]; ring
  rw [he]
  linarith [pair6 a b,pair6 b c,pair6 c a]
theorem solution (n : ℕ) (hn : Odd n) :
    (∀ x y z : ℝ, 0≤x*(x+y)^n+y*(y+z)^n+z*(z+x)^n) ↔ n=1 ∨ n=3 ∨ n=5 := by
  constructor
  · intro h
    by_contra! hn'
    have h7 : 7≤n := by obtain ⟨k,hk⟩:=hn; omega
    have hx := h (-1) 5 (-2)
    have hh : (3:ℝ)^n*7 < (4:ℝ)^n := by
      have k : (4/3:ℝ)^7 ≤ (4/3:ℝ)^n := pow_le_pow_right₀ (by norm_num) h7
      have hpow : (7:ℝ)<(4/3:ℝ)^7 := by norm_num
      have hp := mul_lt_mul_of_pos_right (lt_of_lt_of_le hpow k) (show 0<(3:ℝ)^n by positivity)
      rw [div_pow,div_mul_cancel₀ _ (by positivity : (3:ℝ)^n≠0)] at hp
      nlinarith
    have hneg : (-3:ℝ)^n=-(3:ℝ)^n := by rw [hn.neg_pow]
    norm_num at hx
    rw [hneg] at hx
    linarith
  · rintro (rfl|rfl|rfl) x y z
    · simp only [pow_one]
      nlinarith [sq_nonneg (x+y+z),sq_nonneg x,sq_nonneg y,sq_nonneg z]
    · exact pow3 x y z
    · exact pow5 x y z
#print axioms solution
end LeanMathProofs.Range0301_0350.N0312
