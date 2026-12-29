import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0101_0150.N0123
private lemma weighted (u v c : ℝ) (hu : 0≤u) (hv : 0≤v) (hc : 0<c) (hc1 : c≤1)
    (_h : c=1-u-v) :
    u^3/(1+u)+v^3/(1+v) ≤ (u+v)^3/c := by
  have hu3 : 0≤u^3 := by positivity
  have hv3 : 0≤v^3 := by positivity
  have h1 : u^3/(1+u)≤u^3 := by
    rw [div_le_iff₀ (show 0<1+u by linarith)]
    nlinarith [mul_nonneg hu hu3]
  have h2 : v^3/(1+v)≤v^3 := by
    rw [div_le_iff₀ (show 0<1+v by linarith)]
    nlinarith [mul_nonneg hv hv3]
  have h3 : u^3+v^3≤(u+v)^3 := by
    nlinarith [mul_nonneg (sq_nonneg u) hv, mul_nonneg hu (sq_nonneg v)]
  have h4 : (u+v)^3≤(u+v)^3/c := by
    rw [le_div_iff₀ hc]
    nlinarith [mul_nonneg (show 0≤(u+v)^3 by positivity) (show 0≤1-c by linarith)]
  linarith
theorem mr2026_j735 (a b c : ℝ) (hab : b≤a) (hb : 1≤b) (hc : 0<c) (hc1 : c≤1)
    (hs : a+b+c=3) :
    1/a+1/b+1/c ≥ a^2+b^2+c^2 := by
  have ha : 1≤a := le_trans hb hab
  have hap : 0<a := by linarith
  have hbp : 0<b := by linarith
  have hh := weighted (a-1) (b-1) c (by linarith) (by linarith) hc hc1 (by linarith)
  have ra : 1/a-a^2 = -3*(a-1)-(a-1)^3/a := by field_simp; ring
  have rb : 1/b-b^2 = -3*(b-1)-(b-1)^3/b := by field_simp; ring
  have rc : 1/c-c^2 = -3*(c-1)+(1-c)^3/c := by field_simp; ring
  have eq1 : 1+(a-1)=a := by ring
  have eq2 : 1+(b-1)=b := by ring
  have eq3 : a-1+(b-1)=1-c := by linarith
  rw [eq1,eq2,eq3] at hh
  linarith
#print axioms mr2026_j735
end LeanMathProofs.Range0101_0150.N0123
