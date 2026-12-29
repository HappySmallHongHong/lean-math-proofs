import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring
/-! CMS COMC 2010 B4 parts (a),(b), official pp.14–16.
https://cms.math.ca/wp-content/uploads/2024/06/comc2010-official-solutions-en.pdf#page=14
Positive real function f(x)=fractional part of x+1/x. Part (c) not claimed. -/
namespace LeanMathProofs.Range1001_1050.N1047
noncomputable def f (x:ℝ) := Int.fract (x+1/x)
theorem part_a (x:ℝ) (hx:0<x) :
    f x=x ↔ ∃ n:ℤ,2≤n ∧ x=1/(n:ℝ) := by
  unfold f
  rw [Int.fract_eq_iff]
  constructor
  · rintro ⟨_,hx1,n,hn⟩
    have hinv : 1/x=(n:ℝ) := by linarith
    have hn1 : (1:ℝ)<n := by rw [←hinv]; exact (lt_div_iff₀ hx).2 (by linarith)
    have hn1' : (1:ℤ)<n := by exact_mod_cast hn1
    refine ⟨n,by omega,?_⟩
    have hnz : (n:ℝ)≠0 := by positivity
    apply (eq_div_iff hnz).2
    field_simp at hinv
    linarith
  · rintro ⟨n,hn,rfl⟩
    have hn' : (2:ℝ)≤n := by exact_mod_cast hn
    have hnpos : (0:ℝ)<n := by linarith
    refine ⟨by positivity, (div_lt_iff₀ hnpos).2 (by linarith),n,?_⟩
    field_simp
theorem part_b (a:ℤ) (ha:1<a) :
    let x:ℝ := (a:ℝ)/(a+1)
    f x=1/((a:ℝ)^2+a) ∧ x≠f x ∧ f (f x)=f x := by
  dsimp
  have ha' : (1:ℝ)<a := by exact_mod_cast ha
  have hapos : (0:ℝ)<a := by linarith
  have hden : (1:ℝ)<(a:ℝ)^2+a := by nlinarith [sq_nonneg ((a:ℝ)-1)]
  have hf : f ((a:ℝ)/(a+1))=1/((a:ℝ)^2+a) := by
    unfold f
    rw [Int.fract_eq_iff]
    refine ⟨by positivity,(div_lt_iff₀ (by linarith : 0<(a:ℝ)^2+a)).2 (by linarith),2,?_⟩
    field_simp
    ring
  refine ⟨hf,?_,?_⟩
  · rw [hf]
    intro h
    field_simp at h
    nlinarith
  · rw [hf]
    have hi : (2:ℤ)≤a^2+a := by nlinarith
    apply (part_a _ (by positivity)).2
    exact ⟨a^2+a,hi,by push_cast; rfl⟩
#print axioms part_a
#print axioms part_b
end LeanMathProofs.Range1001_1050.N1047
