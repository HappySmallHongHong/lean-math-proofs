import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q13.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=3
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=6
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1778
open BigOperators

noncomputable def quad (A B C x:ℝ) := A*x^2+B*x+C
theorem same_pair (A B C x y:ℝ) (_ha:A≠0) (hne:x≠y) (h:quad A B C x=quad A B C y) : A*(x+y)+B=0 := by
  have e:(x-y)*(A*(x+y)+B)=0 := by unfold quad at h; linear_combination h
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)
theorem no_three (A B C x y z:ℝ) (ha:A≠0) (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
 (hx:quad A B C x=0) (hy:quad A B C y=0) (hz:quad A B C z=0) : False := by
  have h1:=same_pair A B C x y ha hxy (hx.trans hy.symm)
  have h2:=same_pair A B C x z ha hxz (hx.trans hz.symm)
  have e:A*(y-z)=0:=by linear_combination h1-h2
  exact hyz (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha))
def possible (a:ℝ) : Prop := a≠112 ∧ a≠131 ∧ a≠146 ∧ ∃ A B C D E F:ℝ,A≠0 ∧ D≠0 ∧
  quad A B C (quad D E F 112)=0 ∧ quad A B C (quad D E F 131)=0 ∧ quad A B C (quad D E F 146)=0 ∧ quad A B C (quad D E F a)=0
theorem matched (A B C D E F x y z t:ℝ) (hA:A≠0) (hD:D≠0)
 (hxy:x≠y) (hxz:x≠z) (hxt:x≠t) (hyz:y≠z) (hyt:y≠t) (hzt:z≠t)
 (hx:quad A B C (quad D E F x)=0) (hz:quad A B C (quad D E F z)=0) (ht:quad A B C (quad D E F t)=0)
 (h:quad D E F x=quad D E F y) : x+y=z+t := by
  have h1:=same_pair D E F x y hD hxy h
  have hzx:quad D E F x≠quad D E F z := by
    intro e
    have h2:=same_pair D E F x z hD hxz e
    have hh:D*(y-z)=0 := by linear_combination h1-h2
    exact hyz (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hD))
  have htx:quad D E F x≠quad D E F t := by
    intro e
    have h2:=same_pair D E F x t hD hxt e
    have hh:D*(y-t)=0 := by linear_combination h1-h2
    exact hyt (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hD))
  have hzt':quad D E F z=quad D E F t := by
    by_contra! hn
    exact no_three A B C _ _ _ hA hzx htx hn hx hz ht
  have h2:=same_pair D E F z t hD hzt hzt'
  have hh:D*((x+y)-(z+t))=0 := by linear_combination h1-h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hD)
theorem only (a:ℝ) (h:possible a) : a=97 ∨ a=127 ∨ a=165 := by
  rcases h with ⟨ha1,ha2,ha3,A,B,C,D,E,F,hA,hD,h1,h2,h3,h4⟩
  by_cases e12:quad D E F 112=quad D E F 131
  · have e:=matched A B C D E F 112 131 146 a hA hD (by norm_num) (by norm_num) ha1.symm (by norm_num) ha2.symm ha3.symm h1 h3 h4 e12
    left; linarith
  by_cases e13:quad D E F 112=quad D E F 146
  · have e:=matched A B C D E F 112 146 131 a hA hD (by norm_num) (by norm_num) ha1.symm (by norm_num) ha3.symm ha2.symm h1 h2 h4 e13
    right; left; linarith
  by_cases e23:quad D E F 131=quad D E F 146
  · have e:=matched A B C D E F 131 146 112 a hA hD (by norm_num) (by norm_num) ha2.symm (by norm_num) ha3.symm ha1.symm h2 h1 h4 e23
    right; right; linarith
  exact False.elim (no_three A B C _ _ _ hA e12 e13 e23 h1 h2 h3)
theorem witness97 : possible 97 := by
  refine ⟨by norm_num,by norm_num,by norm_num,1,28834,207784864,1,-243,0,by norm_num,by norm_num,?_,?_,?_,?_⟩ <;> norm_num [quad]
theorem witness127 : possible 127 := by
  refine ⟨by norm_num,by norm_num,by norm_num,1,32989,272048224,1,-258,0,by norm_num,by norm_num,?_,?_,?_,?_⟩ <;> norm_num [quad]
theorem witness165 : possible 165 := by
  refine ⟨by norm_num,by norm_num,by norm_num,1,37606,353448480,1,-277,0,by norm_num,by norm_num,?_,?_,?_,?_⟩ <;> norm_num [quad]
theorem answer : (∀ a,possible a ↔ a=97 ∨ a=127 ∨ a=165) ∧ (97+127+165:ℝ)=389 := by
  refine ⟨?_,by norm_num⟩; intro a; constructor
  · exact only a
  · rintro (rfl|rfl|rfl); exact witness97; exact witness127; exact witness165
#print axioms same_pair
#print axioms no_three
#print axioms matched
#print axioms only
#print axioms witness97
#print axioms witness127
#print axioms witness165
#print axioms answer
end LeanMathProofs.Range1751_1800.N1778
