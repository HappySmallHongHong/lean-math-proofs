import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-!
# Euclid 2021 Q7(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021EuclidContest.html
There are three green and four red balls, drawn without replacement until
a color repeats. Both colors will have been drawn exactly when the first
two colors differ. If they differ the third ball necessarily repeats one
color, while if they agree the game already stopped. Label green 0..2
and red 3..6. Every distinct ordered first pair is equiprobable.
-/
namespace LeanMathProofs.Range0101_0150.N0109
def orderedPairs : Finset (ℕ × ℕ) :=
  ((Finset.range 7) ×ˢ (Finset.range 7)).filter (fun p => p.1≠p.2)
def mixedPair : Finset (ℕ × ℕ) :=
  orderedPairs.filter (fun p => (p.1<3 ∧ 3≤p.2) ∨ (p.2<3 ∧ 3≤p.1))
theorem sample_space_card : orderedPairs.card=42 := by decide
theorem favorable_card : mixedPair.card=24 := by decide
theorem probability_both_colors : (mixedPair.card:ℚ)/orderedPairs.card=4/7 := by
  rw [sample_space_card,favorable_card]
  norm_num
#print axioms sample_space_card
#print axioms favorable_card
#print axioms probability_both_colors
end LeanMathProofs.Range0101_0150.N0109
