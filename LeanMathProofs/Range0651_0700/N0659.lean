import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019FermatContest.html
Q24. Monic quadratic x²−(r+7)x+r+87, two distinct negative real
roots iff r belongs to an open interval. Classify exactly. -/
namespace LeanMathProofs.Range0651_0700.N0659
def twoNegative (r : ℝ) : Prop :=
  ∃ a b : ℝ, a<b ∧ b<0 ∧ a^2-(r+7)*a+r+87=0 ∧ b^2-(r+7)*b+r+87=0
theorem interval_iff (r : ℝ) : twoNegative r ↔ -87<r ∧ r< -23 := by
  constructor
  · rintro ⟨a,b,hab,hb,ha,hbr⟩
    have hf : (a-b)*(a+b-r-7)=0 := by nlinarith
    have hsum : a+b=r+7 := by
      rcases mul_eq_zero.mp hf with H|H <;> linarith
    have hprod : a*b=r+87 := by nlinarith [congrArg (fun v : ℝ => a*v) hsum]
    have hap : a<0 := lt_trans hab hb
    have hr1 : -87<r := by nlinarith [mul_pos_of_neg_of_neg hap hb]
    have hr7 : r< -7 := by linarith
    have hd : 0<(r+23)*(r-13) := by
      nlinarith [sq_pos_of_ne_zero (show b-a≠0 by linarith),congrArg (fun v : ℝ => v^2) hsum]
    have hr2 : r< -23 := by
      by_contra h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤r+23 by linarith) (show r-13≤0 by linarith)]
    exact ⟨hr1,hr2⟩
  · rintro ⟨hr1,hr2⟩
    let D : ℝ := (r+23)*(r-13)
    have hD : 0<D := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hs : 0<Real.sqrt D := Real.sqrt_pos.2 hD
    have hsq : (Real.sqrt D)^2=D := Real.sq_sqrt hD.le
    let a : ℝ := (r+7-Real.sqrt D)/2
    let b : ℝ := (r+7+Real.sqrt D)/2
    have hab : a<b := by dsimp [a,b]; linarith
    have hsum : a+b=r+7 := by dsimp [a,b]; ring
    have hprod : a*b=r+87 := by dsimp [a,b,D] at *; nlinarith
    have ha : a<0 := by dsimp [a]; linarith
    have hb : b<0 := by
      by_contra H
      have hh : 0≤b := le_of_not_gt H
      nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le hh]
    refine ⟨a,b,hab,hb,?_,?_⟩
    · nlinarith [congrArg (fun v : ℝ => a*v) hsum]
    · nlinarith [congrArg (fun v : ℝ => b*v) hsum]
theorem answer : (-87:ℤ)^2+(-23:ℤ)^2=8098 := by decide
#print axioms interval_iff
#print axioms answer
end LeanMathProofs.Range0651_0700.N0659
