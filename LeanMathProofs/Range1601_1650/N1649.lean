import Mathlib

/- CMS CLMC2026 C3. Equilateral triangle through (0,0),(p,1),(2,q), positive q, has determinant area rounding to 15.
   Exact squared side-length equalities and determinant area; positivity q suffices. -/

namespace LeanMathProofs.Range1601_1650.N1649
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem area (p q : ℝ) (hq : 0<q)
    (h1 : p^2+1=4+q^2) (h2 : p^2+1=(2-p)^2+(q-1)^2) :
    29/2 < |p*q-2|/2 ∧ |p*q-2|/2 < 31/2 := by
  have h3 : 4*p=q^2-2*q+4 := by nlinarith
  have h4 : (q^2-2*q+4)^2=(4*p)^2 := by rw [←h3]
  have h5 : (q^2+4)*(q^2-4*q-8)=0 := by nlinarith
  have h6 : q^2-4*q-8=0 := by
    rcases mul_eq_zero.mp h5 with H|H
    · nlinarith [sq_nonneg q]
    · exact H
  have hp : p=(q+6)/2 := by linarith
  have hq1 : 54/10<q := by nlinarith [sq_nonneg q]
  have hq2 : q<56/10 := by nlinarith [sq_nonneg (q-2)]
  have H : p*q-2=5*q+2 := by nlinarith
  rw [H,abs_of_pos (by linarith)]
  constructor <;> linarith

#print axioms area
end LeanMathProofs.Range1601_1650.N1649
