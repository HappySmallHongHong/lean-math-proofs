import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace LeanMathProofs.Range0101_0150.N0119
private theorem tangent (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    3-u-v ≤ 1/(u*v) := by
  rw [le_div_iff₀ (mul_pos hu hv)]
  by_cases hs : 3-u-v≥0
  · have h1 : 4*u*v≤(u+v)^2 := by nlinarith [sq_nonneg (u-v)]
    have h2 := mul_nonneg hs (show 0≤(u+v)^2-4*u*v by linarith)
    have h3 := mul_nonneg (sq_nonneg (u+v-2)) (show 0≤u+v+1 by linarith)
    nlinarith
  · have h1 := mul_nonpos_of_nonpos_of_nonneg (show 3-u-v≤0 by linarith) (show 0≤u*v by positivity)
    linarith
theorem mr2026_j722 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : 11*a+5*b+c≤24) : 3/(a*b)+1/(b*c)+1/(c*a)≥2 := by
  have t1 := tangent a (b/2) ha (by positivity)
  have t2 := tangent (b/2) (c/3) (by positivity) (by positivity)
  have t3 := tangent (c/3) a (by positivity) ha
  have e1 : 1/(a*(b/2))=2/(a*b) := by field_simp
  have e2 : 1/(b/2*(c/3))=6/(b*c) := by field_simp; ring
  have e3 : 1/(c/3*a)=3/(c*a) := by field_simp
  rw [e1] at t1
  rw [e2] at t2
  rw [e3] at t3
  simp only [div_eq_mul_inv, one_mul] at t1 t2 t3 ⊢
  linarith
#print axioms mr2026_j722
end LeanMathProofs.Range0101_0150.N0119
