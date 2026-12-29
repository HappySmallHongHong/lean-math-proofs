import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! CEMC 2012 Hypatia Q3(c). Orthogonality of the two parabola chords
through the vertex Q is expressed by their two-dimensional dot product. -/
namespace LeanMathProofs.Range1001_1050.N1020
theorem parabola_triangle (p q r : ℤ) (hp : p ≠ q) (hr : r ≠ q)
    (h : (p-q)*(r-q)+(p^2-q^2)*(r^2-q^2)=0) :
    2*q+p+r=0 := by
  have hf : (p-q)*(r-q)*(1+(p+q)*(r+q))=0 := by nlinarith
  have hpr : (p-q)*(r-q) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hr)
  have hab : (p+q)*(r+q) = -1 := by
    have hh := (mul_eq_zero.mp hf).resolve_left hpr
    linarith
  have hu : (p+q).natAbs * (r+q).natAbs = 1 := by
    rw [← Int.natAbs_mul, hab]; decide
  have hpa : (p+q).natAbs = 1 := Nat.eq_one_of_dvd_one ⟨(r+q).natAbs, hu.symm⟩
  have pa : p+q=1 ∨ p+q= -1 := by omega
  rcases pa with pa|pa <;> rw [pa] at hab <;> linarith
#print axioms parabola_triangle
end LeanMathProofs.Range1001_1050.N1020
