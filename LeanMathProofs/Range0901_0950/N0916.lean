import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Sababheh–Furuichi–Moradi, JMI17(2023), Theorem 2.3 p354,
   https://files.ele-math.com/articles/jmi-17-24.pdf#page=6.
   p-radical convex ratio refinement, in fact valid for p≥1. -/
namespace LeanMathProofs.Range0901_0950.N0916
open Set
theorem solution (f:ℝ→ℝ) (p a b t:ℝ) (hp:1≤p)
    (hf:ConvexOn ℝ (Ici 0) (fun x=>f (x^(1/p)))) (h0:f 0=0)
    (ha:0<a) (hb:0<b) (ht:0≤t) (ht':t≤1) :
    f ((1-t)*a+t*b) ≤ (((1-t)*a+t*b)^p / ((1-t)*a^p+t*b^p))*((1-t)*f a+t*f b) := by
  let g (x:ℝ):=f (x^(1/p))
  have hg0:g 0=0 := by
    dsimp [g]
    rw [Real.zero_rpow (by positivity : (1/p:ℝ)≠0),h0]
  have back (x:ℝ) (hx:0≤x) : g (x^p)=f x := by
    dsimp [g]
    rw [←Real.rpow_mul hx,show p*(1/p)=1 by field_simp,Real.rpow_one]
  let x:ℝ := (1-t)*a+t*b
  let y:ℝ := (1-t)*a^p+t*b^p
  have hx:0≤x := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') ha.le) (mul_nonneg ht hb.le)
  have hy:0<y := by
    have hA:=Real.rpow_pos_of_pos ha p
    have hB:=Real.rpow_pos_of_pos hb p
    rcases eq_or_lt_of_le ht with h|h
    · have H:t=0 := h.symm
      simp [y,H,hA]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hA.le) (mul_pos h hB)
  have hxy:x^p≤y := by
    simpa [x,y,smul_eq_mul] using (convexOn_rpow hp).2 (show a∈Ici 0 from ha.le) (show b∈Ici 0 from hb.le) (sub_nonneg.mpr ht') ht (by ring :1-t+t=1)
  let s:ℝ := x^p/y
  have hs:0≤s := div_nonneg (Real.rpow_nonneg hx _) hy.le
  have hs':s≤1 := (div_le_one hy).mpr hxy
  have H := hf.2 (show y∈Ici 0 from hy.le) (show (0:ℝ)∈Ici 0 by simp) hs (sub_nonneg.mpr hs') (by ring :s+(1-s)=1)
  change g (s*y+(1-s)*0)≤s*g y+(1-s)*g 0 at H
  have E:s*y=x^p := div_mul_cancel₀ _ hy.ne'
  rw [mul_zero,add_zero,E,back _ hx,hg0,mul_zero,add_zero] at H
  have J := hf.2 (show a^p∈Ici 0 from Real.rpow_nonneg ha.le _) (show b^p∈Ici 0 from Real.rpow_nonneg hb.le _) (sub_nonneg.mpr ht') ht (by ring :1-t+t=1)
  change g y≤(1-t)*g (a^p)+t*g (b^p) at J
  rw [back _ ha.le,back _ hb.le] at J
  exact H.trans (mul_le_mul_of_nonneg_left J hs)
#print axioms solution
end LeanMathProofs.Range0901_0950.N0916
