import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC 2022 Galois Q2(c).
P=(0,k); line L1 slope 3/2; perpendicular L2 slope m,
Q=(q,0); parallel L3 through Q has intercept r so R=(0,r).
Ordinary area from vertical base PR and horizontal height q. -/
namespace LeanMathProofs.Range0751_0800.N0771
def possible (k : ℝ) : Prop := 0<k ∧ ∃ m q r : ℝ,
  m*(3/2) = -1 ∧ 0=m*q+k ∧ 0=(3/2)*q+r ∧ |k-r| * |q|/2=351

theorem answer (k : ℝ) : possible k ↔ k=12 := by
  constructor
  · rintro ⟨hk,m,q,r,hm,hq,hr,ha⟩
    have hm' : m = -2/3 := by linarith
    rw [hm'] at hq
    have hq' : q=3*k/2 := by linarith
    have hqpos : 0≤q := by linarith
    have hrpos : 0≤k-r := by linarith
    rw [abs_of_nonneg hrpos,abs_of_nonneg hqpos] at ha
    have hs : k^2=144 := by
      have hr' : r= -9*k/4 := by linarith
      rw [hq',hr'] at ha
      nlinarith
    have hfactor : (k-12)*(k+12)=0 := by nlinarith
    rcases mul_eq_zero.mp hfactor with h|h <;> linarith
  · rintro rfl
    refine ⟨by norm_num, -2/3,18,-27,?_⟩
    norm_num
#print axioms answer
end LeanMathProofs.Range0751_0800.N0771
