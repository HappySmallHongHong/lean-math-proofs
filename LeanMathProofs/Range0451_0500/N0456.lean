import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0451_0500.N0456
def h (f g : ℝ→ℝ) (x : ℝ) := f x^2+g x^2
theorem solution (f g : ℝ→ℝ)
    (hf : ∀ x y, f (x+y)=f x*g y+g x*f y)
    (hg : ∀ x y, g (x+y)=g x*g y-f x*f y)
    (hne : ∃ a, f a≠0) :
    f 0=0∧g 0=1∧ h f g 5*h f g (-5)=1 ∧
    ((∀ x, -10≤f x∧f x≤10∧ -10≤g x∧g x≤10) → h f g 2021=1) := by
  obtain ⟨a,ha⟩:=hne
  have hf0 := hf a 0
  have hg0 := hg a 0
  rw [add_zero] at hf0 hg0
  have hh0 : (f 0)*(f a^2+g a^2)=0 := by linear_combination -(g a)*hf0+(f a)*hg0
  have hga : 0<f a^2+g a^2 := by positivity
  have hfz : f 0=0 := (mul_eq_zero.mp hh0).resolve_right (ne_of_gt hga)
  rw [hfz] at hf0
  have hgz : g 0=1 := by
    have hh : f a*(g 0-1)=0 := by nlinarith only [hf0]
    rcases mul_eq_zero.mp hh with h|h
    · contradiction
    · linarith
  have hzero : h f g 0=1 := by simp [h,hfz,hgz]
  have hmul (x y : ℝ) : h f g (x+y)=h f g x*h f g y := by
    simp only [h,hf,hg]; ring
  have hinv (x : ℝ) : h f g x*h f g (-x)=1 := by rw [←hmul,add_neg_cancel,hzero]
  refine ⟨hfz,hgz,hinv 5,?_⟩
  intro hb
  have hlim (x : ℝ) : h f g x≤200 := by
    obtain ⟨h1,h2,h3,h4⟩:=hb x
    have h5 := mul_nonneg (show 0≤10-f x by linarith) (show 0≤10+f x by linarith)
    have h6 := mul_nonneg (show 0≤10-g x by linarith) (show 0≤10+g x by linarith)
    unfold h; nlinarith only [h5,h6]
  have hpow (x : ℝ) (n : ℕ) : h f g ((n:ℝ)*x)=h f g x^n := by
    induction n with
    | zero => norm_num [hzero]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hmul,ih,pow_succ]
  have hle (x : ℝ) : h f g x≤1 := by
    by_contra hh
    have hgt : 1<h f g x := lt_of_not_ge hh
    obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (200:ℝ) hgt
    rw [←hpow] at hn
    exact (not_lt_of_ge (hlim _)) hn
  have hnneg (x : ℝ) : 0≤h f g x := by unfold h; positivity
  have hprod := hinv 2021
  have h1:=hle 2021
  have h2:=hle (-2021)
  have hm := mul_le_mul_of_nonneg_left h2 (hnneg 2021)
  linarith
#print axioms solution
end LeanMathProofs.Range0451_0500.N0456
