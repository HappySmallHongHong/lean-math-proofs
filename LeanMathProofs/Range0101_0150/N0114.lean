import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
/-!
# Euclid 2025 Q5(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html
A lock code has distinct a,b,c between 1 and 40, includes 20 and 30,
and b is the strict minimum. The sorted set of three numbers is determined
by its third member k; the minimum must be b, and the remaining two elements
can occur in either order. The finite enumeration below implements the
original exact condition directly.
-/
namespace LeanMathProofs.Range0101_0150.N0114
def admissible (a b c : ℕ) : Prop :=
  1≤a ∧ a≤40 ∧ 1≤b ∧ b≤40 ∧ 1≤c ∧ c≤40 ∧
  b<a ∧ b<c ∧ a≠c ∧
  (a=20 ∨ b=20 ∨ c=20) ∧ (a=30 ∨ b=30 ∨ c=30)

-- Each possible third value yields exactly two codes; the minimum is
-- placed in the middle. The list contains both orders of the other values.
def others : List ℕ :=
  (List.range 41).filter fun k => decide (1≤k ∧ k≠20 ∧ k≠30)
def codesFor (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  if k<20 then [(20,k,30),(30,k,20)]
  else [(k,20,30),(30,20,k)]
def codes : List (ℕ × ℕ × ℕ) := others.flatMap codesFor

theorem mem_codes_iff (a b c : ℕ) : (a,b,c) ∈ codes ↔ admissible a b c := by
  simp [codes,others,List.mem_flatMap,List.mem_filter,List.mem_range,
    admissible]
  constructor
  · rintro ⟨k,⟨hk, hk'⟩,hm⟩
    by_cases h : k<20
    · simp [codesFor,h] at hm
      rcases hm with hm | hm <;> omega
    · simp [codesFor,h] at hm
      rcases hm with hm | hm <;> omega
  · intro h
    rcases h with ⟨ha,ha',hb,hb',hc,hc',hba,hbc,hac,h20,h30⟩
    rcases h20 with h20 | h20 | h20 <;> rcases h30 with h30 | h30 | h30
    · omega
    · omega
    · refine ⟨b,⟨by omega,by omega⟩,?_⟩
      simp [codesFor,show b<20 by omega,h20,h30]
    · refine ⟨c,⟨by omega,by omega⟩,?_⟩
      simp [codesFor,show ¬ c<20 by omega,h20,h30]
    · omega
    · refine ⟨a,⟨by omega,by omega⟩,?_⟩
      simp [codesFor,show ¬ a<20 by omega,h20,h30]
    · refine ⟨b,⟨by omega,by omega⟩,?_⟩
      simp [codesFor,show b<20 by omega,h20,h30]
    · omega
    · omega

theorem no_duplicates : codes.Nodup := by decide
theorem code_count : codes.length=76 := by decide
#print axioms mem_codes_iff
#print axioms no_duplicates
#print axioms code_count
end LeanMathProofs.Range0101_0150.N0114
