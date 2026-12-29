import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace LeanMathProofs.Range0101_0150.N0118
theorem mr2026_j721 (t : ℝ) :
    (∃ a b c : ℝ, a*b+b*c+c*a=3 ∧
       (a^3+b^3+c^3)/3=(a-1)*(b-1)*(c-1)+1 ∧ a+b+c=t) ↔
      t=3 ∨ t=-(3+Real.sqrt 21)/2 := by
  have hs : (Real.sqrt 21)^2=21 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 21
  constructor
  · rintro ⟨a,b,c,hq,hc,rfl⟩
    have hprod : (a+b+c-3)*((a+b+c)^2+3*(a+b+c)-3)=0 := by
      have hh := congrArg (fun x : ℝ => x*(a+b+c)) hq
      dsimp only at hh
      nlinarith
    rcases mul_eq_zero.mp hprod with h|h
    · left; linarith
    · right
      have hb : 9≤(a+b+c)^2 := by nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
      have hf : (2*(a+b+c)+3-Real.sqrt 21)*(2*(a+b+c)+3+Real.sqrt 21)=0 := by nlinarith
      rcases mul_eq_zero.mp hf with hf|hf
      · exfalso
        have hlt : Real.sqrt 21 < 5 := by nlinarith
        have hgt : 0 < Real.sqrt 21 := by nlinarith
        have hh : (a+b+c)^2 < 9 := by
          have h1 : -3 < a+b+c := by linarith
          have h2 : a+b+c < 3 := by linarith
          nlinarith [mul_pos (show 0 < 3-(a+b+c) by linarith) (show 0 < 3+(a+b+c) by linarith)]
        linarith
      · linarith
  · rintro (rfl|ht)
    · exact ⟨1,1,1,by norm_num,by norm_num,by norm_num⟩
    · have ht2 : t^2+3*t-3=0 := by rw [ht]; nlinarith
      have htneg : t< -3 := by
        have hsqrt : 3<Real.sqrt 21 := by nlinarith
        linarith
      have hdisc : 0≤t^2-9 := by nlinarith
      let a := (t+Real.sqrt (t^2-9))/3
      let c := t-2*a
      have hd : (Real.sqrt (t^2-9))^2=t^2-9 := Real.sq_sqrt hdisc
      have hq : a*a+a*c+c*a=3 := by dsimp [a,c]; nlinarith
      have hsum : a+a+c=t := by dsimp [c]; ring
      have hpoly : t^3-12*t+9=0 := by nlinarith [congrArg (fun v : ℝ => v*(t-3)) ht2]
      refine ⟨a,a,c,hq,?_,hsum⟩
      have hh := congrArg (fun x : ℝ => x*(a+a+c)) hq
      dsimp only at hh
      have hpoly' : (a+a+c)^3-12*(a+a+c)+9=0 := by rwa [hsum]
      linear_combination (1/3:ℝ)*hpoly' - hh + hq
#print axioms mr2026_j721
end LeanMathProofs.Range0101_0150.N0118
