import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0051_0100.N0095
theorem crux5168 (f : ℝ → ℝ) :
    (∀ x y : ℝ, (1/2)*f (2*x*y-1)+f x*f y=4*x*y-1) ↔
    ∀ x : ℝ, f x = -2*x^2 := by
  constructor
  · intro h
    have h0 : f 0 = 0 := by
      by_contra hn
      have hconst (x : ℝ) : f x=f 0 := by
        have h1 := h x 0
        have h2 := h 0 0
        simp only [mul_zero,zero_sub] at h1 h2
        have hz : (f x-f 0)*f 0=0 := by nlinarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
      have h1 := h 1 1
      have hh := h 0 0
      norm_num at h1 hh
      rw [hconst 1] at h1
      rw [hconst (-1)] at hh
      linarith
    have hm1 : f (-1) = -2 := by
      have hh := h 0 0
      norm_num [h0] at hh
      linarith
    have h1 : f 1 = -2 := by
      have hh := h (-1) (-1)
      norm_num [hm1] at hh
      linarith
    let g (x : ℝ) := -f x/2
    have g0 : g 0=0 := by simp [g,h0]
    have g1 : g 1=1 := by norm_num [g,h1]
    have ge (x : ℝ) : g (-x)=g x := by
      have ha := h (-x) (-1)
      have hb := h x 1
      have he : 2*(-x)*(-1)-1=2*x*1-1 := by ring
      rw [he,hm1] at ha
      rw [h1] at hb
      dsimp only [g]
      nlinarith
    have gm (x y : ℝ) : g (x*y)=g x*g y := by
      have ha := h x y
      have hb := h (x*y) 1
      have he : 2*(x*y)*1-1=2*x*y-1 := by ring
      rw [he,h1] at hb
      dsimp only [g]
      nlinarith
    have gr (x : ℝ) : g (2*x-1)=4*g x-4*x+1 := by
      have hh := h x 1
      rw [h1] at hh
      simp only [mul_one] at hh
      dsimp only [g]
      linarith
    have gshift (x : ℝ) : g (x+1)=g x+2*x+1 := by
      have ha := gr (x+1)
      have hb := gr (-x)
      have he : 2*(-x)-1= -(2*(x+1)-1) := by ring
      rw [he,ge,ge x] at hb
      linarith
    intro x
    by_cases hx : x=0
    · subst x; norm_num [h0]
    · have hxi : x*(1/x)=1 := by field_simp
      have hm := gm x (1/x)
      rw [hxi,g1] at hm
      have hm' := gm x (1/x+1)
      have hh : x*(1/x+1)=x+1 := by rw [mul_add,hxi,mul_one]; ring
      rw [hh,gshift (1/x),gshift x] at hm'
      have hz := congrArg (fun t : ℝ => t*x) hm'
      dsimp only at hz
      have hxx : x*(1/x)=1 := hxi
      have he : (2*(1/x))*x=2 := by field_simp
      have hz2 : 2*x^2=2*g x := by nlinarith [congrArg (fun t : ℝ => t*x) hm, congrArg (fun t : ℝ => t*g x) he]
      dsimp only [g] at hz2
      linarith
  · intro h x y
    rw [h,h,h]
    ring
#print axioms crux5168
end LeanMathProofs.Range0051_0100.N0095
