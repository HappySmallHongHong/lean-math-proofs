import Mathlib.Tactic
namespace LeanMathProofs.Corrections.C0056
/- Official Hamilton Olympiad 2024, Q3 solution PDF p.4; one prose coefficient error.
   Each of 2a+5b+11c people gives one answer; answer values are respectively 1,4,10.
   The prose immediately before (2) gives 2a+6b+10c as the count, inconsistent for every
   nonempty admissible group configuration. The formula (2) and final answer are correct. -/
theorem respondent_count_and_sum (a b c : ℕ) :
    (2*a+5*b+11*c=4*(a+b+c) ∧ 2*a+20*b+110*c=6*(2*a+5*b+11*c)) ↔
       ∃ k : ℕ, a=19*k ∧ b=3*k ∧ c=5*k := by
  constructor
  · rintro ⟨h1,h2⟩; exact ⟨c/5,by omega,by omega,by omega⟩
  · rintro ⟨k,rfl,rfl,rfl⟩; omega
theorem source_count_fails (a b c : ℕ)
    (h1 : 2*a+5*b+11*c=4*(a+b+c))
    (h2 : 2*a+20*b+110*c=6*(2*a+5*b+11*c))
    (hne : 0<a+b+c) :
    2*a+6*b+10*c < 2*a+5*b+11*c := by
  obtain ⟨k,rfl,rfl,rfl⟩ := (respondent_count_and_sum a b c).1 ⟨h1,h2⟩
  omega
theorem counterexample :
    2*19+6*3+10*5=106 ∧ 2*19+5*3+11*5=108 ∧
    2*19+20*3+110*5=6*108 := by norm_num
#print axioms respondent_count_and_sum
#print axioms source_count_fails
#print axioms counterexample
end LeanMathProofs.Corrections.C0056
