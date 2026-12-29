import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
/-! CEMC 2023 Galois Q1(c).
If the rectangular grid has a+2 rows and b+2 columns, its interior
has a*b pieces and its outer border has (a+2)*(b+2)−a*b pieces.
Positive interior sizes a,b capture all grids with 14 internal pieces.
-/
namespace LeanMathProofs.Range0751_0800.N0774
def possible (e : ℕ) : Prop := ∃ a b : ℕ, 0<a ∧ 0<b ∧ a*b=14 ∧
  e=(a+2)*(b+2)-14

theorem answer (e : ℕ) : possible e ↔ e=22 ∨ e=34 := by
  constructor
  · rintro ⟨a,b,ha,hb,hp,he⟩
    have h1 : a≤14 := by nlinarith [Nat.mul_le_mul_left a (show 1≤b by omega)]
    have h2 : b≤14 := by nlinarith [Nat.mul_le_mul_right b (show 1≤a by omega)]
    interval_cases a <;> omega
  · rintro (rfl|rfl)
    · exact ⟨2,7,by decide,by decide,by decide,by decide⟩
    · exact ⟨1,14,by decide,by decide,by decide,by decide⟩
#print axioms answer
end LeanMathProofs.Range0751_0800.N0774
