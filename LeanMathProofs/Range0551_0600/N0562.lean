import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Zuo & Serfling, General notions of statistical depth function, Def2.1,
https://www.stt.msu.edu/~zuo/papers_html/annals001.pdf#page=5 .
All P1–P4 specialized to one-dimensional symmetric location-scale
family (e.g. affine images of the uniform distribution on [-1,1]).
Parameters center c, positive scale s. -/
namespace LeanMathProofs.Range0551_0600.N0562
structure Depth where
  D : ℝ→ℝ→ℝ→ℝ
  nonneg : ∀ c s x,0<s→0≤D c s x
  affine : ∀ c s x a b,0<s→a≠0→D (a*c+b) (|a| * s) (a*x+b)=D c s x
  center : ∀ c s x,0<s→D c s x≤D c s c
  radial : ∀ c s x t,0<s→0≤t→t≤1→D c s x≤D c s (c+t*(x-c))
  vanish : ∀ c s ε,0<s→0<ε→∃ M,∀ x,M≤|x|→D c s x≤ε
theorem reflection (P : Depth) (c s x : ℝ) (hs : 0<s) : P.D c s (2*c-x)=P.D c s x := by
  have h:=P.affine c s x (-1) (2*c) hs (by norm_num)
  have e1 : -1*c+2*c=c := by ring
  have e2 : |(-1:ℝ)| * s=s := by norm_num
  have e3 : -1*x+2*c=2*c-x := by ring
  rwa [e1,e2,e3] at h
noncomputable def formula (c s x : ℝ) := max 0 (1-|x-c|/s)
noncomputable def model : Depth where
  D:=formula
  nonneg:=by intros; exact le_max_left _ _
  affine:=by
    intro c s x a b hs ha
    unfold formula
    have e : a*x+b-(a*c+b)=a*(x-c) := by ring
    rw [e,abs_mul]
    have h : |a| * |x-c|/(|a| * s)=|x-c|/s := by field_simp [abs_ne_zero.mpr ha,ne_of_gt hs]; ring
    rw [h]
  center:=by
    intro c s x hs
    unfold formula
    rw [sub_self,abs_zero,zero_div,sub_zero,max_eq_right zero_le_one]
    exact max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (x-c)) (le_of_lt hs)])
  radial:=by
    intro c s x t hs ht ht1
    unfold formula
    have e : c+t*(x-c)-c=t*(x-c) := by ring
    rw [e,abs_mul,abs_of_nonneg ht]
    apply max_le_max le_rfl
    have h : t*|x-c|≤|x-c| := by nlinarith [mul_le_mul_of_nonneg_right ht1 (abs_nonneg (x-c))]
    have hh: t*|x-c|/s≤|x-c|/s := (div_le_div_iff_of_pos_right hs).mpr h
    linarith
  vanish:=by
    intro c s ε hs he
    refine ⟨|c|+s,?_⟩
    intro x hx
    unfold formula
    have hh:=abs_add_le (x-c) c
    have h1 : s≤|x-c| := by rw [sub_add_cancel] at hh; linarith
    have h2 : 1≤|x-c|/s := (le_div_iff₀ hs).mpr (by simpa)
    exact max_le (le_of_lt he) (by linarith)
#print axioms reflection
#print axioms model
end LeanMathProofs.Range0551_0600.N0562
