import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Radulescu et al. (2012), Theorem 2.2 (Lemma 2.1 used internally). https://files.ele-math.com/articles/mia-15-16.pdf#page=2 -/
namespace LeanMathProofs.Range0301_0350.N0314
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
private theorem generic (f : ℝ → ℝ) (ho : ∀ x, f (-x) = -f x) (hm : Monotone f)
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
noncomputable def sp (p x : ℝ) : ℝ := if 0≤x then x^p else -(-x)^p
private theorem odd_sp (p : ℝ) (hp : 1≤p) (x : ℝ) : sp p (-x) = -sp p x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [sp,h.not_le,neg_nonneg.mpr h.le]
  · simp [sp,Real.zero_rpow (by linarith : p≠0)]
  · simp [sp,h.le,show ¬0≤-x by linarith]
private theorem mono_sp (p : ℝ) (hp : 1≤p) : Monotone (sp p) := by
  intro x y hxy
  by_cases hx : 0≤x
  · have hy := hx.trans hxy
    simp [sp,hx,hy,Real.rpow_le_rpow hx hxy (by linarith : 0≤p)]
  · by_cases hy : 0≤y
    · simp only [sp,if_neg hx,if_pos hy]
      have hn : 0≤(-x)^p := Real.rpow_nonneg (by linarith [lt_of_not_ge hx]) _
      have hm : 0≤y^p := Real.rpow_nonneg hy _
      linarith
    · simp only [sp,if_neg hx,if_neg hy,neg_le_neg_iff]
      exact Real.rpow_le_rpow (by linarith [lt_of_not_ge hy]) (by linarith) (by linarith)
private theorem superadd (p : ℝ) (hp : 1≤p) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    sp p x+sp p y≤sp p (x+y) := by
  simp only [sp,if_pos hx,if_pos hy,if_pos (add_nonneg hx hy)]
  by_cases h : x+y=0
  · have hx' : x=0 := by linarith
    have hy' : y=0 := by linarith
    simp [hx',hy',Real.zero_rpow (by linarith : p≠0)]
  have ht : 0<x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h)
  have ha := Real.rpow_le_self_of_le_one (div_nonneg hx ht.le) ((div_le_one ht).2 (by linarith : x≤x+y)) hp
  have hb := Real.rpow_le_self_of_le_one (div_nonneg hy ht.le) ((div_le_one ht).2 (by linarith : y≤x+y)) hp
  rw [Real.div_rpow hx ht.le] at ha
  rw [Real.div_rpow hy ht.le] at hb
  have hc : x/(x+y)+y/(x+y)=1 := by rw [← add_div,div_self h]
  have he : x^p/(x+y)^p+y^p/(x+y)^p≤1 := by linarith
  rw [← add_div,div_le_one (Real.rpow_pos_of_pos ht p)] at he
  exact he
private theorem multiplicative (p : ℝ) (hp : 1≤p) (x y : ℝ) :
    sp p (x*y)=sp p x*sp p y := by
  rcases lt_trichotomy x 0 with hx|rfl|hx <;> rcases lt_trichotomy y 0 with hy|rfl|hy
  · rw [sp,if_pos (mul_nonneg_of_nonpos_of_nonpos hx.le hy.le),sp,if_neg hx.not_le,sp,if_neg hy.not_le]
    rw [← neg_mul_neg,Real.mul_rpow (by linarith : 0≤-x) (by linarith : 0≤-y)]
    ring
  · simp [sp,Real.zero_rpow (by linarith : p≠0)]
  · rw [sp,if_neg (mul_neg_of_neg_of_pos hx hy).not_le,sp,if_neg hx.not_le,sp,if_pos hy.le,← neg_mul,Real.mul_rpow (by linarith : 0≤-x) hy.le]
    ring
  · simp [sp,Real.zero_rpow (by linarith : p≠0)]
  · simp [sp,Real.zero_rpow (by linarith : p≠0)]
  · simp [sp,Real.zero_rpow (by linarith : p≠0)]
  · rw [sp,if_neg (mul_neg_of_pos_of_neg hx hy).not_le,sp,if_pos hx.le,sp,if_neg hy.not_le,← mul_neg,Real.mul_rpow hx.le (by linarith : 0≤-y)]
    ring
  · simp [sp,Real.zero_rpow (by linarith : p≠0)]
  · rw [sp,if_pos (mul_nonneg hx.le hy.le),sp,if_pos hx.le,sp,if_pos hy.le,Real.mul_rpow hx.le hy.le]
theorem solution (p : ℝ) (hp : 1≤p) (x y z : ℝ) :
    0≤sp p x*sp p (x+y)+sp p y*sp p (y+z)+sp p z*sp p (z+x) := by
  have h := generic (sp p) (odd_sp p hp) (mono_sp p hp) (superadd p hp) x y z
  rw [← multiplicative p hp,← multiplicative p hp,← multiplicative p hp]
  convert h using 2 <;> ring
theorem source_signed_power (p x : ℝ) (hp : 1≤p) :
    sp p x = x*|x|^(p-1) := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · have hn : 0 < -x := by linarith
    rw [sp,if_neg hx.not_le,abs_of_neg hx]
    have he : (-x)^p=(-x) * (-x)^(p-1) := by
      calc
        (-x)^p=(-x)^(1+(p-1)) := by congr 1; ring
        _=_ := by rw [Real.rpow_add hn,Real.rpow_one]
    rw [he]
    ring
  · simp [sp,Real.zero_rpow (by linarith : p≠0)]
  · rw [sp,if_pos hx.le,abs_of_pos hx]
    calc
      x^p=x^(1+(p-1)) := by congr 1; ring
      _=_ := by rw [Real.rpow_add hx,Real.rpow_one]
theorem source_form (p : ℝ) (hp : 1≤p) (x y z : ℝ) :
    0≤(x*|x|^(p-1))*((x+y)*|x+y|^(p-1))+
       (y*|y|^(p-1))*((y+z)*|y+z|^(p-1))+
       (z*|z|^(p-1))*((z+x)*|z+x|^(p-1)) := by
  simpa only [source_signed_power _ _ hp] using solution p hp x y z
#print axioms source_signed_power
#print axioms source_form
#print axioms solution
end LeanMathProofs.Range0301_0350.N0314
