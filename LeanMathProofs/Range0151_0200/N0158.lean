import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Crux 52(6), p269, MA352; Leningrad Mathematical Olympiad 1995 P5.
The cyclic labels are ZMod 27; an equilateral triple is i,i+9,i+18. -/
namespace LeanMathProofs.Range0151_0200.N0158
open Finset
open scoped BigOperators
abbrev D := ZMod 27

set_option maxHeartbeats 2000000 in
theorem solution (b : D → ℕ) (hb : ∀ i, b i≤1)
    (hsep : ∀ i, b i+b (i+1)+b (i+2)≤1) :
    ∃ i : D, b i=0 ∧ b (i+9)=0 ∧ b (i+18)=0 := by
  classical
  by_contra hn
  have htri (i : D) : 1≤b i+b (i+9)+b (i+18) := by
    by_contra hh
    apply hn
    exact ⟨i,by omega,by omega,by omega⟩
  have shift (a : D) : ∑ i : D, b (i+a) = ∑ i : D, b i :=
    Equiv.sum_comp (Equiv.addRight a) b
  have hs1 := Finset.sum_le_sum (s:=(univ : Finset D)) (fun i _ => hsep i)
  have hs2 := Finset.sum_le_sum (s:=(univ : Finset D)) (fun i _ => htri i)
  simp only [sum_add_distrib,shift,sum_const_nat,card_univ,ZMod.card] at hs1 hs2
  have hsum : ∑ i : D, b i = 9 := by omega
  have heq (i : D) : b i+b (i+1)+b (i+2)=1 := by
    by_contra hh
    have hsi := hsep i
    have hstrict : b i+b (i+1)+b (i+2)<1 := by omega
    have hlt := Finset.sum_lt_sum (s:=(univ : Finset D)) (fun j _ => hsep j)
      ⟨i,mem_univ _,hstrict⟩
    simp only [sum_add_distrib,shift,sum_const_nat,card_univ,ZMod.card,hsum] at hlt
    omega
  have hperiod (i : D) : b (i+3)=b i := by
    have h1 := heq i
    have h2 := heq (i+1)
    rw [show i+1+1=i+2 by rw [add_assoc]; congr 1,show i+1+2=i+3 by rw [add_assoc]; congr 1] at h2
    omega
  have h9 (i : D) : b (i+9)=b i := by
    calc
      b (i+9)=b ((i+6)+3) := by rw [add_assoc]; congr 1
      _=b (i+6) := hperiod _
      _=b ((i+3)+3) := by rw [add_assoc]; congr 1
      _=b (i+3) := hperiod _
      _=b i := hperiod _
  have h18 (i : D) : b (i+18)=b i := by
    rw [show i+18=i+9+9 by rw [add_assoc]; congr 1,h9,h9]
  have hall (i : D) : b i=1 := by
    have hi := htri i
    rw [h9,h18] at hi
    have hbi := hb i
    omega
  have h0 := heq 0
  rw [hall 0,hall (0+1),hall (0+2)] at h0
  omega
end LeanMathProofs.Range0151_0200.N0158
#print axioms LeanMathProofs.Range0151_0200.N0158.solution
