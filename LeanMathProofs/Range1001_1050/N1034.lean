import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
/-! Fuchs et al, Náboj – A somehow different competition, Mathematics
Competitions 34(1) (2021) p53, Náboj 2015 P51.
https://www.wfnmc.org/Journal%202021%201.pdf#page=55 .
Coefficients via factorization (Vieta), positive right-triangle roots. -/
namespace LeanMathProofs.Range1001_1050.N1034
def Fits (a b c m : ℝ) : Prop :=
  0<a ∧ 0<b ∧ a<c ∧ b<c ∧ a^2+b^2=c^2 ∧
  a+b+c=15*Real.sqrt 2 ∧ a*b*c=195*Real.sqrt 2 ∧ m=a*b+a*c+b*c

theorem unique (a b c m : ℝ) (h : Fits a b c m) : m=281/2 := by
  rcases h with ⟨ha,hb,hac,hbc,hpy,hs,hp,hm⟩
  have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsum2 : (a+b+c)^2=450 := by rw [hs]; nlinarith only [hs2]
  have hcsum : c*(a+b+c)=c*(15*Real.sqrt 2) := congrArg (c*·) hs
  have hab : 2*a*b=450-30*Real.sqrt 2*c := by
    nlinarith only [hsum2,hpy,hcsum]
  have hquad : Real.sqrt 2*c^2-15*c+13*Real.sqrt 2=0 := by
    have hmul : c*(2*a*b)=c*(450-30*Real.sqrt 2*c) := congrArg (fun x:ℝ => c*x) hab
    nlinarith
  have hfact : (c-Real.sqrt 2)*(2*c-13*Real.sqrt 2)=0 := by
    have ht : Real.sqrt 2*(Real.sqrt 2*c^2-15*c+13*Real.sqrt 2)=Real.sqrt 2*0 := congrArg (fun x:ℝ => Real.sqrt 2*x) hquad
    have hs3 : (Real.sqrt 2)^2*c^2=2*c^2 := by rw [hs2]
    nlinarith
  rcases mul_eq_zero.mp hfact with hsmall | hlarge
  · have hc : c=Real.sqrt 2 := sub_eq_zero.mp hsmall
    have hc2 : c*c=2 := by rw [hc]; nlinarith
    have hab2 : a*b < c*c := (mul_lt_mul_of_pos_right hac hb).trans (mul_lt_mul_of_pos_left hbc (by linarith))
    have hlt : (a*b)*c < (c*c)*c := mul_lt_mul_of_pos_right hab2 (by linarith)
    rw [hp,hc2,hc] at hlt
    linarith
  · have hc : c=13*Real.sqrt 2/2 := by linarith
    have hc2 : c^2=169/2 := by rw [hc]; nlinarith
    nlinarith only [hsum2,hpy,hc2,hm]

theorem attainable : Fits (6*Real.sqrt 2) (5*Real.sqrt 2/2) (13*Real.sqrt 2/2) (281/2) := by
  have hsq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hpos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  unfold Fits
  refine ⟨by positivity,by positivity,by linarith,by linarith,by nlinarith,by ring,?_,by nlinarith⟩
  calc
    6*Real.sqrt 2*(5*Real.sqrt 2/2)*(13*Real.sqrt 2/2)=195/2*(Real.sqrt 2)^2*Real.sqrt 2 := by ring
    _=195*Real.sqrt 2 := by rw [hsq]; ring
#print axioms unique
#print axioms attainable
end LeanMathProofs.Range1001_1050.N1034
