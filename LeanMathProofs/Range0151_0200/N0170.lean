import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Euclid 2016 Q6(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2016/2016EuclidContest.html
Sorted side lengths x,x+d,x+2d of a right triangle (positive, d≥0).
The Pythagorean equation and one side equal to 60 determine the area.
The theorem is bidirectional with witnesses for all three possibilities.
-/
namespace LeanMathProofs.Range0151_0200.N0170
def Config (S x d : ℝ) : Prop :=
  0<x ∧ 0≤d ∧ x^2+(x+d)^2=(x+2*d)^2 ∧
  (x=60 ∨ x+d=60 ∨ x+2*d=60) ∧ S=x*(x+d)/2
theorem areas_iff (S : ℝ) :
    (∃ x d, Config S x d) ↔ S=2400 ∨ S=1350 ∨ S=864 := by
  constructor
  · rintro ⟨x,d,hx,hd,htri,hside,harea⟩
    have hfactor : (x-3*d)*(x+d)=0 := by nlinarith
    have hxd : x=3*d := by rcases mul_eq_zero.mp hfactor with h | h <;> linarith
    rcases hside with h | h | h
    · left
      have hdd : d=20 := by linarith
      rw [h,hdd] at harea
      norm_num at harea
      exact harea
    · right; left
      have hdd : d=15 := by linarith
      have hxx : x=45 := by linarith
      rw [hxx,hdd] at harea
      norm_num at harea
      exact harea
    · right; right
      have hdd : d=12 := by linarith
      have hxx : x=36 := by linarith
      rw [hxx,hdd] at harea
      norm_num at harea
      exact harea
  · rintro (rfl|rfl|rfl)
    · exact ⟨60,20,by norm_num [Config]⟩
    · exact ⟨45,15,by norm_num [Config]⟩
    · exact ⟨36,12,by norm_num [Config]⟩
#print axioms areas_iff
end LeanMathProofs.Range0151_0200.N0170
