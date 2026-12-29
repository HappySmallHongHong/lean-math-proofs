import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Tran Duc Son, INTEGERS 26 (2026), A44, proof of Theorem 3, page 3.
We formalize exactly the independent local obstruction at 5, not the full
Nagell–Ljunggren equation theorem. -/
namespace LeanMathProofs.Range0051_0100.N0061

def repunit5 (x : ℤ) : ℤ := x^4+x^3+x^2+x+1

private theorem mod25_fact (a : ZMod 25) : a^4+a^3+a^2+a+1 ≠ 0 := by
  fin_cases a <;> decide

-- No integer fifth cyclotomic value is divisible by 25.
theorem not_dvd25 (x : ℤ) : ¬ (25:ℤ) ∣ repunit5 x := by
  intro hd
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (repunit5 x) 25).mpr hd
  unfold repunit5 at h
  push_cast at h
  exact mod25_fact (x : ZMod 25) h

-- In a putative cube solution, the cube root cannot be divisible by 5.
theorem solution (x y : ℤ) (h : repunit5 x = y^3) : ¬ (5:ℤ) ∣ y := by
  rintro ⟨t,rfl⟩
  apply not_dvd25 x
  refine ⟨5*t^3, ?_⟩
  rw [h]
  ring
end LeanMathProofs.Range0051_0100.N0061
#print axioms LeanMathProofs.Range0051_0100.N0061.not_dvd25
#print axioms LeanMathProofs.Range0051_0100.N0061.solution
