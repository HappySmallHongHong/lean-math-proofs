import Mathlib

/- KneserNeyContinuationCounts — Kneser Ney1995 Eq13 context-type count; Chen Goodman1999 §2.7 Eqs13–14 supplementary exact interpolation
Actual finite repeated independent context-symbol records; raw vs distinct predecessor frequencies, continuation probabilities and normalized two-count discount allocation.
https://www-i6.informatik.rwth-aachen.de/publications/download/951/KneserReinhardNeyHermann--ImprovedBacking-offforM-gramLanguageModeling--1995.pdf -/
namespace LeanMathProofs.Range1951_2000.N1953
def records : List (ℕ × ℕ) := List.replicate 10 (0,0) ++ [(0,1),(1,1),(2,1)]
def raw (j : ℕ) := (records.filter fun a => a.2=j).length
def contexts (j : ℕ) := (records.filter fun a => a.2=j).map Prod.fst |>.toFinset
theorem counts : raw 0=10 ∧ raw 1=3 ∧ (contexts 0).card=1 ∧ (contexts 1).card=3 := by decide
theorem continuation : ((contexts 0).card:ℚ)/4=1/4 ∧ ((contexts 1).card:ℚ)/4=3/4 := by
  rw [counts.2.2.1,counts.2.2.2]
  norm_num
def interp (c t D p : ℚ) := (c-D)/t+(2*D/t)*p
theorem normalized (a b D p : ℚ) (h : a+b ≠ 0) :
    interp a (a+b) D p+interp b (a+b) D (1-p)=1 := by
  unfold interp
  field_simp
  ring
theorem actual_discount : (2*(1/2:ℚ)/11)=1/11 ∧ interp 10 11 (1/2) (1/4)+interp 1 11 (1/2) (3/4)=1 := by norm_num [interp]
#print axioms counts
#print axioms continuation
#print axioms normalized
#print axioms actual_discount
end LeanMathProofs.Range1951_2000.N1953
