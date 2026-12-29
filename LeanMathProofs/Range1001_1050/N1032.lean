import Mathlib.Tactic
/-! Mathematics Competitions 33(2) (2020), sample Kangaroo 2019 Cadet P30,
pp62–64, https://www.wfnmc.org/Journal%202020%202.pdf#page=66 .
Alternate Grey Kangaroo 2019 Q25. -/
namespace LeanMathProofs.Range1001_1050.N1032
open Finset
def block (a : ℕ→ℕ) (i : ℕ) := a i+a (i+1)+a (i+2)+a (i+3)+a (i+4)
def total (a : ℕ→ℕ) := ∑ i∈range 18, a i
theorem periodic (a : ℕ→ℕ) (h : ∀ i, i<14 → block a i=199) (i : ℕ) (hi:i<13) :
    a (i+5)=a i := by
  have h1:=h i (by omega)
  have h2:=h (i+1) (by omega)
  unfold block at *
  rw [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega,show i+1+3=i+4 by omega,show i+1+4=i+5 by omega] at h2
  omega
theorem answer (a : ℕ→ℕ) (h : ∀ i, i<14 → block a i=199) (ht : total a=700) :
    a 8+a 9=96 := by
  have h0:=h 0 (by decide)
  have h1:=h 5 (by decide)
  have h2:=h 10 (by decide)
  have h3:=h 13 (by decide)
  have h4:=periodic a h 8 (by decide)
  have h5:=periodic a h 9 (by decide)
  unfold total at ht
  simp [Finset.sum_range_succ] at ht
  norm_num [block] at h0 h1 h2 h3
  norm_num at h4 h5
  omega
def exampleTrain (i : ℕ) := if i%5=3 ∨ i%5=4 then 48 else if i%5=2 then 33 else 35
theorem feasible : (∀ i, i<14 → block exampleTrain i=199) ∧ total exampleTrain=700 := by
  constructor
  · intro i hi; interval_cases i <;> decide
  · decide
#print axioms periodic
#print axioms answer
#print axioms feasible
end LeanMathProofs.Range1001_1050.N1032
