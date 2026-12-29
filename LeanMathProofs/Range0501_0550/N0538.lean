import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022FermatContest.html
Q21. Three bags each hold a pair of six distinct bars, all weights
1..15, each bag's total M. Find possible M and count. -/
namespace LeanMathProofs.Range0501_0550.N0538
def config (M a b c d e f : ℕ) : Prop :=
  1≤a ∧ a≤15 ∧ 1≤b ∧ b≤15 ∧ 1≤c ∧ c≤15 ∧ 1≤d ∧ d≤15 ∧
  1≤e ∧ e≤15 ∧ 1≤f ∧ f≤15 ∧
  a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ a≠f ∧ b≠c ∧ b≠d ∧ b≠e ∧ b≠f ∧
  c≠d ∧ c≠e ∧ c≠f ∧ d≠e ∧ d≠f ∧ e≠f ∧
  a+b=M ∧ c+d=M ∧ e+f=M
def feasible (M : ℕ) := ∃ a b c d e f,config M a b c d e f
theorem bound (M a b c d e f : ℕ) (h : config M a b c d e f) :
    7≤M ∧ M≤25 := by
  obtain ⟨ha1,ha2,hb1,hb2,hc1,hc2,hd1,hd2,he1,he2,hf1,hf2,
    hab,hac,had,hae,haf,hbc,hbd,hbe,hbf,hcd,hce,hcf,hde,hdf,hef,hAB,hCD,hEF⟩:=h
  let s : Finset ℕ := {a,b,c,d,e,f}
  have hsc : s.card=6 := by simp [s,hab,hac,had,hae,haf,hbc,hbd,hbe,hbf,hcd,hce,hcf,hde,hdf,hef]
  constructor
  · by_contra H
    have hsub : s ⊆ Finset.Icc 1 5 := by
      intro x hx
      simp [s] at hx
      rw [Finset.mem_Icc]
      omega
    have hc := Finset.card_le_card hsub
    rw [hsc] at hc
    norm_num at hc
  · by_contra H
    have hsub : s ⊆ Finset.Icc 11 15 := by
      intro x hx
      simp [s] at hx
      rw [Finset.mem_Icc]
      omega
    have hc := Finset.card_le_card hsub
    rw [hsc] at hc
    norm_num at hc
theorem feasible_iff (M : ℕ) : feasible M ↔ 7≤M ∧ M≤25 := by
  constructor
  · rintro ⟨a,b,c,d,e,f,h⟩
    exact bound M a b c d e f h
  · rintro ⟨hl,hu⟩
    by_cases hh : M≤16
    · refine ⟨1,M-1,2,M-2,3,M-3,?_⟩
      unfold config
      omega
    · refine ⟨M-15,15,M-14,14,M-13,13,?_⟩
      unfold config
      omega
def possibleValues : Finset ℕ := Finset.Icc 7 25
theorem member_iff (M : ℕ) : M∈possibleValues ↔ feasible M := by
  simp [possibleValues,feasible_iff]
theorem answer : possibleValues.card=19 := by decide
#print axioms bound
#print axioms feasible_iff
#print axioms member_iff
#print axioms answer
end LeanMathProofs.Range0501_0550.N0538
