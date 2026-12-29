import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012),
Heavenly P2 p13, https://www.wfnmc.org/Journal%202012%202.pdf#page=17 .
Least factorial index with gcd(x,y)=999 and lcm(x,y)=n!. -/
namespace LeanMathProofs.Range1001_1050.N1015
def Fits (n:ℕ) : Prop := ∃ x y : ℕ, 0<x ∧ 0<y ∧ Nat.gcd x y=999 ∧ Nat.lcm x y=n.factorial
theorem lower (n : ℕ) (h : Fits n) : 37≤n := by
  obtain ⟨x,y,_,_,hg,hl⟩:=h
  have hd : Nat.gcd x y ∣ Nat.lcm x y := (Nat.gcd_dvd_left x y).trans (Nat.dvd_lcm_left x y)
  rw [hg,hl] at hd
  have hh : 37 ∣ n.factorial := (by decide : 37 ∣ 999).trans hd
  exact (Nat.Prime.dvd_factorial (by decide : Nat.Prime 37)).mp hh
theorem attained : Fits 37 := by
  refine ⟨999,Nat.factorial 37,by decide, Nat.factorial_pos _, ?_⟩
  have h27 : 27 ∣ Nat.factorial 36 := Nat.dvd_factorial (by decide) (by decide)
  obtain ⟨k,hk⟩:=h27
  have hd : 999 ∣ Nat.factorial 37 := by
    refine ⟨k,?_⟩
    rw [Nat.factorial_succ,hk]
    omega
  exact ⟨Nat.gcd_eq_left hd, Nat.dvd_antisymm (Nat.lcm_dvd hd (dvd_refl _)) (Nat.dvd_lcm_right _ _)⟩
theorem least : IsLeast {n : ℕ | Fits n} 37 := ⟨attained,fun _ h=>lower _ h⟩
#print axioms lower
#print axioms attained
#print axioms least
end LeanMathProofs.Range1001_1050.N1015
