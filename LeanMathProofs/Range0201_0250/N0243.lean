import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-!
# Euclid 2019 Q10(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019EuclidContest.html
Amir has three pairs of colored cards, Brigitte two pairs; each draws
uniformly without replacement, alternating with Amir first. Label each
hand's cards consecutively with color index n/2. Amir wins exactly on
either disjoint event: first two of his cards match, or his first two
differ, his third repeats a color, and Brigitte's first two differ.
Otherwise Brigitte repeats by her third turn before Amir's fourth.
Uniform ordered first-three labels for Amir and first-two for Brigitte
are independent; their exact sample counts and favorable counts are below.
-/
namespace LeanMathProofs.Range0201_0250.N0243
def aSamples : List (ℕ×ℕ×ℕ) :=
  (((List.range 6).flatMap fun a => (List.range 6).flatMap fun b =>
    (List.range 6).map fun c => (a,b,c))).filter fun t =>
      let (a,b,c) := t; decide (a≠b ∧ a≠c ∧ b≠c)
def aSecond : List (ℕ×ℕ×ℕ) := aSamples.filter fun t => decide (t.1/2=t.2.1/2)
def aThird : List (ℕ×ℕ×ℕ) := aSamples.filter fun t =>
  let (a,b,c) := t; decide (a/2≠b/2 ∧ (a/2=c/2 ∨ b/2=c/2))
def bSamples : List (ℕ×ℕ) :=
  (((List.range 4).flatMap fun a => (List.range 4).map fun b => (a,b))).filter
    fun t => decide (t.1≠t.2)
def bDifferent : List (ℕ×ℕ) := bSamples.filter fun t => decide (t.1/2≠t.2/2)

theorem a_sample_count : aSamples.length=120 := by decide
theorem a_second_count : aSecond.length=24 := by decide
theorem a_third_count : aThird.length=48 := by decide
theorem b_sample_count : bSamples.length=12 := by decide
theorem b_different_count : bDifferent.length=8 := by decide

theorem amir_win_probability :
    (aSecond.length:ℚ)/aSamples.length+
    ((aThird.length:ℚ)/aSamples.length)*((bDifferent.length:ℚ)/bSamples.length)=7/15 := by
  rw [a_sample_count,a_second_count,a_third_count,b_sample_count,b_different_count]
  norm_num
#print axioms a_sample_count
#print axioms a_second_count
#print axioms a_third_count
#print axioms b_sample_count
#print axioms b_different_count
#print axioms amir_win_probability
end LeanMathProofs.Range0201_0250.N0243
