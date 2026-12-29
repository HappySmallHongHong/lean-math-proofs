import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-!
# Euclid 2023 Q7(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023EuclidContest.html
After conditioning on the first marble red and third blue, seven labeled
marbles remain for seven exchangeable positions: two red, five blue.
In a uniform random permutation, each ordered pair of distinct labels
at the last two positions is equally likely. The finite sample space
below represents those pairs, with red labels 0,1 and blue labels 2..6.
-/
namespace LeanMathProofs.Range0101_0150.N0112
def orderedPairs : Finset (ℕ × ℕ) :=
  ((Finset.range 7) ×ˢ (Finset.range 7)).filter (fun p => p.1≠p.2)
def bothBlue : Finset (ℕ × ℕ) :=
  orderedPairs.filter (fun p => 2≤p.1 ∧ 2≤p.2)
theorem sample_space_card : orderedPairs.card=42 := by decide
theorem favorable_card : bothBlue.card=20 := by decide
theorem conditional_probability : (bothBlue.card:ℚ)/orderedPairs.card=10/21 := by
  rw [sample_space_card,favorable_card]
  norm_num
#print axioms sample_space_card
#print axioms favorable_card
#print axioms conditional_probability
end LeanMathProofs.Range0101_0150.N0112
