import Mathlib.Tactic
/-! CMS COMC 2011 C3, official problem p.3, solutions pp.23–26.
https://cms.math.ca/wp-content/uploads/2024/06/comc2011-official-solutions-en.pdf#page=3
The greedy frog jumps eight or seven when possible, otherwise one. -/
namespace LeanMathProofs.Range1001_1050.N1050
def A (n:ℕ) : ℕ := n/8+n%8
def B (n:ℕ) : ℕ := n/7+n%7
theorem recurrences (n:ℕ) :
    A 0=0 ∧ B 0=0 ∧
    (0<n → A n=1+A (if 8≤n then n-8 else n-1)) ∧
    (0<n → B n=1+B (if 7≤n then n-7 else n-1)) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro hn
    unfold A
    split <;> omega
  · intro hn
    unfold B
    split <;> omega
theorem illustration : A 40=5 ∧ B 40=10 := by decide
theorem part_a : ∃ n:ℕ,200<n ∧ B n<A n := ⟨231,by decide,by decide⟩
theorem part_b : B 343≤A 343 ∧ ∀ n:ℕ,B n≤A n → n≤343 := by
  refine ⟨by decide,?_⟩
  intro n hn
  unfold A B at hn
  omega
#print axioms recurrences
#print axioms part_a
#print axioms part_b
end LeanMathProofs.Range1001_1050.N1050
