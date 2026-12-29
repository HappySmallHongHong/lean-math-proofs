import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0631
set_option maxRecDepth 10000 in
lemma bounded (a : Fin 60) : 0<a.val → 0<60-a.val →
  Nat.lcm a.val (60-a.val)=273 → a.val=21 ∨ a.val=39 := by
  fin_cases a <;> decide
theorem solution (a b : ℕ) (ha : 0<a) (hb : 0<b) :
  a+b=60 ∧ Nat.lcm a b=273 ↔ (a=21 ∧ b=39) ∨ (a=39 ∧ b=21) := by
  constructor
  · rintro ⟨hs,hl⟩
    have hba : b=60-a := by omega
    rw [hba] at hl
    have hc := bounded ⟨a,by omega⟩ ha (by omega) hl
    change a=21 ∨ a=39 at hc
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
#print axioms solution
end LeanMathProofs.Range0601_0650.N0631
