import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Jaksetic, Pecaric DOI10.7153/mia-18-90,
   Thm3 pp1161–1162: Cauchy-type mean is coordinatewise monotone,
   including derivative on diagonal. -/
namespace LeanMathProofs.Range0651_0700.N0664
open Real Set
noncomputable def M (f : ℝ→ℝ) (x y : ℝ) :=
  if x=y then exp (deriv f x/f x) else (f x/f y)^(1/(x-y))
private noncomputable def S (g : ℝ→ℝ) (x y : ℝ) :=
  if x=y then deriv g x else (g x-g y)/(x-y)
private theorem Ssym (g : ℝ→ℝ) (x y : ℝ) : S g x y=S g y x := by
  unfold S
  by_cases h : x=y
  · simp [h]
  · rw [if_neg h,if_neg (Ne.symm h)]
    field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr (Ne.symm h)]; ring
private theorem Smono {J : Set ℝ} {g : ℝ→ℝ} (hg : ConvexOn ℝ J g)
    (hd : ∀ x∈J,DifferentiableAt ℝ g x) {x X y : ℝ}
    (hx : x∈J) (hX : X∈J) (hy : y∈J) (hxx : x≤X) :
    S g x y≤S g X y := by
  unfold S
  by_cases h : x=y
  · by_cases h' : X=y
    · simp [h,h']
    · rw [if_pos h,if_neg h',h]
      have H := hg.deriv_le_slope hy hX (lt_of_le_of_ne (h ▸ hxx) (Ne.symm h')) (hd y hy)
      simpa [slope_def_field] using H
  · by_cases h' : X=y
    · rw [if_neg h,if_pos h',h']
      have H := hg.slope_le_deriv hx hy (lt_of_le_of_ne (h' ▸ hxx) h) (hd y hy)
      rw [slope_def_field] at H
      convert H using 1
      field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr (Ne.symm h)]; ring
    · rw [if_neg h,if_neg h']
      exact hg.secant_mono hy hx hX h h' hxx
theorem solution {J : Set ℝ} {f : ℝ→ℝ}
    (hf : ∀ x∈J,0<f x) (hc : ConvexOn ℝ J (fun x=>log (f x)))
    (hd : ∀ x∈J,DifferentiableAt ℝ f x) :
    ∀ x X y Y : ℝ,x∈J→X∈J→y∈J→Y∈J→x≤X→y≤Y→M f x y≤M f X Y := by
  let g z := log (f z)
  have hdg (x : ℝ) (hx : x∈J) : HasDerivAt g (deriv f x/f x) x := by
    have H := ((hasDerivAt_log (hf x hx).ne').comp x (hd x hx).hasDerivAt)
    convert H using 1
    rw [div_eq_mul_inv]; ring
  have hEq (x y : ℝ) (hx : x∈J) (hy : y∈J) : M f x y=exp (S g x y) := by
    unfold M S
    by_cases h : x=y
    · rw [if_pos h,if_pos h,(hdg x hx).deriv]
    · rw [if_neg h,if_neg h,rpow_def_of_pos (div_pos (hf x hx) (hf y hy)),log_div (hf x hx).ne' (hf y hy).ne']
      dsimp [g]
      congr 1; ring
  intro x X y Y hx hX hy hY hxx hyy
  rw [hEq x y hx hy,hEq X Y hX hY]
  apply exp_le_exp.mpr
  have H1 := Smono hc (fun z hz=>(hdg z hz).differentiableAt) hx hX hy hxx
  have H2 := Smono hc (fun z hz=>(hdg z hz).differentiableAt) hy hY hX hyy
  rw [Ssym g y X,Ssym g Y X] at H2
  exact H1.trans H2
#print axioms solution
end LeanMathProofs.Range0651_0700.N0664
