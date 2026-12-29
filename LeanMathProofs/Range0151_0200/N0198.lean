import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0151_0200.N0198
theorem swiss2025_final_q2 (f : ℝ → ℝ) (hp : ∀ x, 0<x → 0<f x) :
    (∀ x y, 0<x → 0<y → y*min (f (x*y)) (f x)=min (f (x/y)) (f x)) ↔
      ∃ c : ℝ, 0<c ∧ ∀ x, 0<x → f x=c/x := by
  constructor
  · intro h
    have hdec (x y : ℝ) (hx : 0<x) (hy : 1<y) : f (x*y)<f x := by
      by_contra! hh
      have he := h x y hx (by linarith)
      rw [min_eq_right hh] at he
      have hab := min_le_right (f (x/y)) (f x)
      have hp' := hp x hx
      nlinarith [mul_pos (sub_pos.mpr hy) hp']
    have hscale (x y : ℝ) (hx : 0<x) (hy : 1<y) : y*f (x*y)=f x := by
      have he := h x y hx (by linarith)
      have h1 := hdec x y hx hy
      have h2 := hdec (x/y) y (div_pos hx (by linarith)) hy
      rw [div_mul_cancel₀ x (by linarith : y≠0)] at h2
      rwa [min_eq_left h1.le,min_eq_right h2.le] at he
    refine ⟨f 1,hp 1 (by norm_num),?_⟩
    intro x hx
    rcases lt_trichotomy x 1 with hh|he|hh
    · have hinv : 1<1/x := by rw [lt_div_iff₀ hx]; linarith
      have hh := hscale x (1/x) hx hinv
      have hxx : x*(1/x)=1 := by field_simp
      rw [hxx] at hh
      rw [← hh]; ring
    · subst x; simp
    · have hh := hscale 1 x (by norm_num) hh
      rw [one_mul] at hh
      apply (eq_div_iff (ne_of_gt hx)).mpr
      linarith
  · rintro ⟨c,hc,hf⟩ x y hx hy
    rw [hf (x*y) (mul_pos hx hy),hf x hx,hf (x/y) (div_pos hx hy)]
    have h1 : c/(x*y)=(c/x)/y := by field_simp
    have h2 : c/(x/y)=y*(c/x) := by field_simp; ring
    rw [h1,h2]
    by_cases hle : y≤1
    · have hm : c/x ≤ c/x/y := (le_div_iff₀ hy).mpr (by nlinarith [mul_nonneg (show 0≤c/x by positivity) (sub_nonneg.mpr hle)])
      have hm' : y*(c/x)≤c/x := by nlinarith [mul_nonneg (show 0≤c/x by positivity) (sub_nonneg.mpr hle)]
      rw [min_eq_right hm,min_eq_left hm']
    · have hge : 1≤y := by linarith
      have hm : c/x/y≤c/x := (div_le_iff₀ hy).mpr (by nlinarith [mul_nonneg (show 0≤c/x by positivity) (sub_nonneg.mpr hge)])
      have hm' : c/x≤y*(c/x) := by nlinarith [mul_nonneg (show 0≤c/x by positivity) (sub_nonneg.mpr hge)]
      rw [min_eq_left hm,min_eq_right hm']
      field_simp; ring
#print axioms swiss2025_final_q2
end LeanMathProofs.Range0151_0200.N0198
