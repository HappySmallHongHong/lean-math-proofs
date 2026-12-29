import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Radulescu et al. (2012), Lemma 2.1. https://files.ele-math.com/articles/mia-15-16.pdf#page=2 -/
namespace LeanMathProofs.Range0301_0350.N0311
private theorem mixed (f : ℝ → ℝ) (ho : ∀ x, f (-x) = -f x) (hm : Monotone f)
    (hs : ∀ x y : ℝ, 0≤x → 0≤y → f x+f y≤f (x+y))
    (a b c : ℝ) (_ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0≤f (a^2-a*b)+f (b^2+b*c)+f (c^2-c*a) := by
  have h0 : f 0=0 := by have h:=ho 0; simp at h; linarith
  have nonneg (x : ℝ) (hx : 0≤x) : 0≤f x := by rw [← h0]; exact hm hx
  have pair (x y : ℝ) (hxy : 0≤x+y) : 0≤f x+f y := by
    have k := hm (show -x≤y by linarith)
    rw [ho] at k
    linarith
  let A := a^2-a*b
  let B := b^2+b*c
  let C := c^2-c*a
  have hB : 0≤B := by dsimp [B]; positivity
  change 0≤f A+f B+f C
  by_cases hA : 0≤A
  · by_cases hC : 0≤C
    · linarith [nonneg A hA,nonneg B hB,nonneg C hC]
    · by_cases hAC : 0≤A+C
      · linarith [pair A C hAC,nonneg B hB]
      · have hBC : 0≤B+C := by
          dsimp [A,B,C] at *
          by_contra! hn
          nlinarith [sq_nonneg (a-b),sq_nonneg (a-2*c),sq_nonneg b,mul_nonneg hb hc]
        linarith [pair B C hBC,nonneg A hA]
  · by_cases hC : 0≤C
    · have hAB : 0≤A+B := by dsimp [A,B]; nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b,mul_nonneg hb hc]
      linarith [pair A B hAB,nonneg C hC]
    · have hsum : -A + -C≤B := by
        dsimp [A,B,C]
        nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b+c)]
      have h := le_trans (hs (-A) (-C) (by linarith) (by linarith)) (hm hsum)
      rw [ho,ho] at h
      linarith
theorem solution (f : ℝ → ℝ) (ho : ∀ x, f (-x) = -f x) (hm : Monotone f)
    (hs : ∀ x y : ℝ, 0≤x → 0≤y → f x+f y≤f (x+y))
    (x y z : ℝ) : 0≤f (x^2+x*y)+f (y^2+y*z)+f (z^2+z*x) := by
  have h0 : f 0=0 := by have h:=ho 0; simp at h; linarith
  have H (a b c : ℝ) (_ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
      0≤f (a^2+a*b)+f (b^2+b*c)+f (c^2+c*a) := by
    have h1 := hm (show 0≤a^2+a*b by positivity)
    have h2 := hm (show 0≤b^2+b*c by positivity)
    have h3 := hm (show 0≤c^2+c*a by positivity)
    linarith
  have M := mixed f ho hm hs
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;> rcases le_total 0 z with hz|hz
  · exact H x y z hx hy hz
  · have h := M (-z) x y (neg_nonneg.mpr hz) hx hy
    convert h using 1; ring_nf
  · have h := M (-y) z x (neg_nonneg.mpr hy) hz hx
    convert h using 1; ring_nf
  · have h := M x (-y) (-z) hx (neg_nonneg.mpr hy) (neg_nonneg.mpr hz)
    convert h using 1; ring_nf
  · have h := M (-x) y z (neg_nonneg.mpr hx) hy hz
    convert h using 1; ring_nf
  · have h := M y (-z) (-x) hy (neg_nonneg.mpr hz) (neg_nonneg.mpr hx)
    convert h using 1; ring_nf
  · have h := M z (-x) (-y) hz (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)
    convert h using 1; ring_nf
  · have h := H (-x) (-y) (-z) (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) (neg_nonneg.mpr hz)
    convert h using 1; ring_nf
#print axioms solution
end LeanMathProofs.Range0301_0350.N0311
