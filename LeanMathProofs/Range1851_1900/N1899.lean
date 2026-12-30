import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Irrational
import Mathlib.Data.Rat.Sqrt

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-nov-genQ5. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/gen/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/gen/solutions.pdf#page=3 -/
namespace LeanMathProofs.Range1851_1900.N1899
open BigOperators

theorem sqrt_irrational : Irrational (Real.sqrt (((11:ℚ)/12 : ℚ):ℝ)) := by
  apply (irrational_sqrt_ratCast_iff_of_nonneg (by norm_num : (0:ℚ)≤11/12)).2
  rw [Rat.isSquare_iff]
  have hnum:((11:ℚ)/12).num=11:=by
    simpa using (Rat.num_div_eq_of_coprime (a:=11) (b:=12) (by decide) (by decide))
  rw [hnum]
  exact fun h=> (by decide : ¬IsSquare (11:ℤ)) h.1
theorem result (a:ℝ) (u v:ℚ) (hu:0<u) (_hv:0<v) (h1:a+Real.sqrt (((11:ℚ)/12 : ℚ):ℝ)=(u:ℝ)) (h2:a^3+Real.sqrt (((11:ℚ)/12 : ℚ):ℝ)=(v:ℝ)) : v=25/54 := by
  classical
  let s:=Real.sqrt (((11:ℚ)/12 : ℚ):ℝ)
  have hs:s^2=(11:ℝ)/12:=by dsimp [s]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  change a+s=(u:ℝ) at h1
  change a^3+s=(v:ℝ) at h2
  have ha:a=(u:ℝ)-s:=by linarith
  have hh:(v:ℝ)=(u:ℝ)^3+11/4*(u:ℝ)+(1/12-3*(u:ℝ)^2)*s:=by
    rw [ha] at h2
    linear_combination -h2 + (3*(u:ℝ)-s)*hs
  have hcoef : (1:ℚ)/12-3*u^2=0 := by
    by_contra hn
    have hn' : (1:ℝ)/12-3*(u:ℝ)^2≠0 := by
      intro eq
      apply hn
      apply Rat.cast_injective (α:=ℝ)
      push_cast
      exact eq
    let q:ℚ:=(v-u^3-11/4*u)/(1/12-3*u^2)
    have eq : (q:ℝ)=s := by
      dsimp [q]; push_cast
      apply (div_eq_iff hn').2
      nlinarith [hh]
    exact sqrt_irrational ⟨q,eq⟩
  have heq:(u-1/6)*(u+1/6)=0:=by linear_combination (-1/3:ℚ)*hcoef
  have hu' : u=1/6:=by
    rcases mul_eq_zero.mp heq with hh|hh <;> linarith
  subst u
  norm_num at hh
  exact_mod_cast (show (v:ℝ)=((25/54:ℚ):ℝ) by norm_num at hh ⊢; exact hh)

#print axioms sqrt_irrational
#print axioms result
end LeanMathProofs.Range1851_1900.N1899
