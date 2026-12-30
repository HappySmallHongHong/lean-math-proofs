import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Guts Round Q4.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/guts/solutions.pdf#page=3
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1720

theorem lower (a b c d : ℤ) (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d)
    (h1 : a*b+c*d=31) (h2 : a*c+b*d=29) : 17≤a+b+c+d := by
  let x := a+d
  let y := b+c
  have hp : x*y=60 := by dsimp [x,y]; linarith only [show (a+d)*(b+c)=a*b+c*d+(a*c+b*d) by ring, h1,h2]
  have hdif : (a-d)*(b-c)=2 := by linear_combination h1-h2
  have hx : 0≤x := by dsimp [x]; omega
  have hy : 0≤y := by dsimp [y]; omega
  by_contra! hsmall
  have hsum : x+y≤16 := by dsimp [x,y]; omega
  have hpair : (x=6 ∧ y=10) ∨ (x=10 ∧ y=6) := by
    have hx' : x≤16 := by omega
    interval_cases x <;> omega
  have heven : ∃ u v : ℤ, a-d=2*u ∧ b-c=2*v := by
    rcases hpair with h|h
    · refine ⟨3-d,5-c,?_⟩
      dsimp [x,y] at h
      omega
    · refine ⟨5-d,3-c,?_⟩
      dsimp [x,y] at h
      omega
  rcases heven with ⟨u,v,hu,hv⟩
  rw [hu,hv] at hdif
  have hdiv : 4*(u*v)=2 := by linear_combination hdif
  omega
theorem attain : ∃ a b c d : ℤ, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ a*b+c*d=31 ∧ a*c+b*d=29 ∧ a+b+c+d=17 := by
  exact ⟨3,7,5,2,by decide⟩
#print axioms lower
#print axioms attain

end LeanMathProofs.Range1701_1750.N1720
