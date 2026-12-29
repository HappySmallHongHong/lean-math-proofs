import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0151_0200.N0197
theorem swiss2024_final_q6 (f : ℝ → ℝ)
    (h : ∀ x y, f (x+y)*f (x-y)≥f x^2-f y^2)
    (hstrict : ∃ x y, f (x+y)*f (x-y)>f x^2-f y^2) :
    (∀ x, 0≤f x)∨(∀ x,f x≤0) := by
  by_contra! hh
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hh
  have hprod (a b : ℝ) : f a*(f b+f (-b))≥0 := by
    have h1 := h ((a+b)/2) ((a-b)/2)
    have h2 := h ((a-b)/2) ((a+b)/2)
    have e1 : (a+b)/2+(a-b)/2=a := by ring
    have e2 : (a+b)/2-(a-b)/2=b := by ring
    have e3 : (a-b)/2+(a+b)/2=a := by ring
    have e4 : (a-b)/2-(a+b)/2= -b := by ring
    rw [e1,e2] at h1
    rw [e3,e4] at h2
    nlinarith
  have hodd (b : ℝ) : f (-b)= -f b := by
    have h1 := hprod u b
    have h2 := hprod v b
    have he : f b+f (-b)=0 := by
      by_contra he
      rcases lt_or_gt_of_ne he with ht|ht
      · have hneg := mul_neg_of_pos_of_neg hv ht
        linarith
      · have hneg := mul_neg_of_neg_of_pos hu ht
        linarith
    linarith
  obtain ⟨x,y,hs⟩ := hstrict
  have hswap := h y x
  have e1 : y+x=x+y := by ring
  have e2 : y-x= -(x-y) := by ring
  rw [e1,e2,hodd] at hswap
  nlinarith
#print axioms swiss2024_final_q6
end LeanMathProofs.Range0151_0200.N0197
