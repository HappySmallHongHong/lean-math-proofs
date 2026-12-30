import Mathlib
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1966
open BigOperators

/-! HMMT Nov 2026 Team Q6, bounded exhaustive certificate after algebraic inequality. -/
theorem bound_a (a b:ℕ) (ha:1<a) (_hb:1<b) (h:a^2∣a+b^2) : a≤b := by
 have hle:=Nat.le_of_dvd (by positivity : 0<a+b^2) h
 by_contra hx
 have hab:b+1≤a := by omega
 nlinarith [Nat.mul_le_mul_left b hab, Nat.mul_le_mul_left a hab]
theorem finite_exclusion : ∀ a b:Fin 35, 1<a.val→1<b.val→¬ a.val^2∣a.val+b.val^2 := by decide
theorem lower (a b:ℕ) (ha:1<a) (hb:1<b) (h:a^2∣a+b^2) : 35≤b := by
 by_contra hh
 have hab:=bound_a a b ha hb h
 exact finite_exclusion ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb h
theorem witness : (25:ℕ)^2∣25+35^2 := by decide

#print axioms bound_a
#print axioms finite_exclusion
#print axioms lower
#print axioms witness
end LeanMathProofs.Range1951_2000.N1966
