import LeanMathProofs.Range0601_0650.N0622
import Mathlib.Tactic
/- Witkowski DOI10.7153/jmi-09-83, Remark10.1 p1090.
   Sharp coefficient criterion for z+a*z^3 to be a Seiffert function. -/
namespace LeanMathProofs.Range0651_0700.N0680
open LeanMathProofs.Range0601_0650.N0622
theorem solution (a : ℝ) :
    S (fun z=>z+a*z^3) ↔ -1/2≤a ∧ a≤4 := by
  constructor
  · intro h
    have H := (h (1/2) (by norm_num) (by norm_num)).2
    norm_num at H
    refine ⟨?_,by linarith⟩
    -- Lower bound extends continuously from the open interval to z=1.
    by_contra! ha
    let e := min (1/2) ((-1-2*a)/(-6*a))
    have ha0 : a<0 := by linarith
    have he : 0<e := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have he1 := min_le_left (1/2:ℝ) ((-1-2*a)/(-6*a))
    have h1 : 0<1-e := by dsimp [e] at he1 ⊢; linarith
    have h2 : 1-e<1 := by linarith
    have H := (h (1-e) h1 h2).1
    have Hd : 0<1+(1-e) := by linarith
    have HH := (div_le_iff₀ Hd).mp H
    dsimp only at HH
    have hm := min_le_right (1/2:ℝ) ((-1-2*a)/(-6*a))
    have hb := (le_div_iff₀ (show 0< -6*a by linarith)).mp hm
    change e*(-6*a)≤-1-2*a at hb
    have hp : 0≤a*(1-e)*(2-e)+1 := by
      have heq : ((1-e)+a*(1-e)^3)*(1+(1-e))-(1-e)=(1-e)^2*(1+a*(1-e)*(2-e)) := by ring
      have hn : 0≤(1-e)^2*(1+a*(1-e)*(2-e)) := by nlinarith
      have HH := nonneg_of_mul_nonneg_right hn (sq_pos_of_pos h1)
      linarith
    have hneg : 0≤(-a)*e^2 := mul_nonneg (by linarith) (sq_nonneg e)
    nlinarith
  · rintro ⟨ha,hb⟩ z hz hz1
    have h1 : 0<1+z := by positivity
    have h2 : 0<1-z := by linarith
    have hz2 : 0≤z^2 := sq_nonneg _
    have hZ : 0≤z*(1+z) := by positivity
    have hY : 0≤z*(1-z) := by positivity
    constructor
    · dsimp only
      apply (div_le_iff₀ h1).mpr
      have H : 0≤1+a*z*(1+z) := by
        have hi : z*(1+z)≤2 := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz1.le)]
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) hZ]
      nlinarith [mul_nonneg hz2 H]
    · dsimp only
      apply (le_div_iff₀ h2).mpr
      have H : 0≤1-a*z*(1-z) := by nlinarith [sq_nonneg (z-1/2),mul_nonneg (sub_nonneg.mpr hb) hY]
      nlinarith [mul_nonneg hz2 H]
#print axioms solution
end LeanMathProofs.Range0651_0700.N0680
