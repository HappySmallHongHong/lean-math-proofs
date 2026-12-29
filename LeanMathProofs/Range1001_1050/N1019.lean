import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC 2012 Hypatia Q1(c). Orthogonal diagonals cross at T, so each
edge satisfies the Pythagorean identity for its adjacent half-diagonals. -/
namespace LeanMathProofs.Range1001_1050.N1019
theorem perimeter (tr ts pq rs sp : ℝ)
    (htr : 0 < tr) (_hts : 0 < ts) (hpq : 0 < pq)
    (hrs : 0 < rs) (hsp : 0 < sp)
    (hqr : tr^2+24^2=51^2)
    (hratio : 11*(24+ts)=12*(32+tr))
    (h1 : pq^2=32^2+24^2)
    (h2 : rs^2=tr^2+ts^2)
    (h3 : sp^2=ts^2+32^2) :
    pq+51+rs+sp=234 := by
  have a : tr = 45 := by
    have h : (tr-45)*(tr+45)=0 := by nlinarith only [hqr]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  have b : ts = 60 := by linarith
  have c : pq = 40 := by
    have h : (pq-40)*(pq+40)=0 := by nlinarith only [h1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  have d : rs = 75 := by
    rw [a,b] at h2
    have h : (rs-75)*(rs+75)=0 := by nlinarith only [h2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  have e : sp = 68 := by
    rw [b] at h3
    have h : (sp-68)*(sp+68)=0 := by nlinarith only [h3]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  linarith
#print axioms perimeter
end LeanMathProofs.Range1001_1050.N1019
