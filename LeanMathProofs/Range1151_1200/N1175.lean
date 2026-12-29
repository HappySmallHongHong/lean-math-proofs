import Mathlib.Tactic
/-! CMS COMC 2009 A4, exam p.2.
https://cms.math.ca/wp-content/uploads/2024/06/comc2009-exam-en.pdf#page=2 -/
namespace LeanMathProofs.Range1151_1200.N1175
def feasible (n:ℕ) : Prop := 0<n ∧ n∣(15*12:ℕ) ∧ 15∣12*n ∧ 12∣15*n
theorem characterization (n:ℕ) : feasible n ↔ n=20 ∨ n=60 ∨ n=180 := by
  constructor
  · rintro ⟨hn,h1,h2,h3⟩
    have hb:=Nat.le_of_dvd (by decide : 0<15*12) h1
    have hd : 20∣n := by omega
    obtain ⟨k,hk⟩:=hd
    subst n
    have hk' : k≤9 := by omega
    interval_cases k <;> norm_num at *
  · rintro (rfl|rfl|rfl) <;> norm_num [feasible]
theorem answer : feasible 20 ∧ ∀ n,feasible n→20≤n := by
  refine ⟨by norm_num [feasible],?_⟩
  intro n hn
  rcases (characterization n).mp hn with rfl|rfl|rfl <;> decide
#print axioms characterization
#print axioms answer
end LeanMathProofs.Range1151_1200.N1175
