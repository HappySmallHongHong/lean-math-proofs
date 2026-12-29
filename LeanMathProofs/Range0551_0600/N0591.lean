import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2020/2020FermatContest.html
Q20. Face i has i+2 dots (i=0..5), one distinct dot removed uniformly,
then an independently uniform face rolled. Outcomes are triples
(face of removed dot, dot index within face, face rolled).
Roll count is j+2 minus 1 iff j is the removed dot's face. -/
namespace LeanMathProofs.Range0551_0600.N0591
abbrev Trial := Fin 6 × Fin 7 × Fin 6
def trials : Finset Trial := Finset.univ.filter (fun p => p.2.1.val<p.1.val+2)
def good : Finset Trial :=
  trials.filter (fun p => (p.2.2.val+2-(if p.2.2=p.1 then 1 else 0))%2=1)
set_option maxRecDepth 10000 in
theorem sample_count : trials.card=162 := by decide
set_option maxRecDepth 10000 in
theorem good_count : good.card=78 := by decide
theorem probability : (good.card:ℚ)/trials.card=13/27 := by
  rw [good_count,sample_count]
  norm_num
#print axioms sample_count
#print axioms good_count
#print axioms probability
end LeanMathProofs.Range0551_0600.N0591
