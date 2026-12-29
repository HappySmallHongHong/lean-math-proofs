import Mathlib

namespace LeanMathProofs.Range1501_1550.N1523

/-- Sorted ages, unique mode 15, median 13, mean 62/5. -/
def AgeSpec (a b c d e : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧
  c = 13 ∧ a + b + c + d + e = 62 ∧
  ∀ k : ℕ, k ≠ 15 → [a,b,c,d,e].count k < [a,b,c,d,e].count 15

theorem youngest_ages (a b c d e : ℕ) (h : AgeSpec a b c d e) :
    a = 7 ∨ a = 8 ∨ a = 9 := by
  rcases h with ⟨ha,hab,hbc,hcd,hde,rfl,hs,hm⟩
  have ha15 : a ≠ 15 := by omega
  have hb15 : b ≠ 15 := by omega
  have hmode := hm 13 (by decide)
  by_cases hd : d = 15 <;> by_cases he : e = 15
  · subst d; subst e
    by_cases hA : a = 13
    · subst a; have : b = 13 := by omega
      subst b; norm_num at hs
    by_cases hB : b = 13
    · subst b
      simp [hA,ha15] at hmode
    by_cases hAB : a = b
    · subst a
      have hh := hm b hb15
      simp [hB, Ne.symm hB, hb15, Ne.symm hb15] at hh
    omega
  · subst d
    simp [ha15,hb15,he,List.count_cons] at hmode
  · subst e
    simp [ha15,hb15,hd,List.count_cons] at hmode
  · simp [ha15,hb15,hd,he,List.count_cons] at hmode

theorem witness_7 : AgeSpec 7 12 13 15 15 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,rfl,by decide,?_⟩
  intro k hk
  by_cases h1 : k=7 <;> by_cases h2 : k=12 <;> by_cases h3 : k=13 <;> simp_all [List.count_cons, eq_comm]

theorem witness_8 : AgeSpec 8 11 13 15 15 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,rfl,by decide,?_⟩
  intro k hk
  by_cases h1 : k=8 <;> by_cases h2 : k=11 <;> by_cases h3 : k=13 <;> simp_all [List.count_cons, eq_comm]
theorem witness_9 : AgeSpec 9 10 13 15 15 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,rfl,by decide,?_⟩
  intro k hk
  by_cases h1 : k=9 <;> by_cases h2 : k=10 <;> by_cases h3 : k=13 <;> simp_all [List.count_cons, eq_comm]

#print axioms youngest_ages
#print axioms witness_7
#print axioms witness_8
#print axioms witness_9

end LeanMathProofs.Range1501_1550.N1523
