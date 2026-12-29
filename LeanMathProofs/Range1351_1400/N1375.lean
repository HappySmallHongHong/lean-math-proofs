import Mathlib.Tactic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

namespace LeanMathProofs.Range1351_1400.N1375
/-! UKMT Hamilton2026 Q2. Rational x strictly between 0 and 1. Function is fractional part of x². Equal fractional parts at 20+x and 26−x.
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/03/Hamilton_Paper_2026.pdf#page=3 -/
theorem classify (x : ℚ) (hx : 0<x) (hx' : x<1) :
    Int.fract ((20+x)^2)=Int.fract ((26-x)^2) ↔
      ∃ m : ℤ, 0<m ∧ m<92 ∧ x=(m:ℚ)/92 := by
  rw [Int.fract_eq_fract]
  constructor
  · rintro ⟨z,hz⟩
    have hh : 92*x-276=(z:ℚ) := by linarith only [show (20+x)^2-(26-x)^2=92*x-276 by ring,hz]
    refine ⟨z+276, ?_,?_,?_⟩
    · exact_mod_cast (show (0:ℚ)<(z:ℚ)+276 by linarith)
    · exact_mod_cast (show (z:ℚ)+276<92 by linarith)
    · push_cast; linarith
  · rintro ⟨m,hm,hm',rfl⟩
    refine ⟨m-276,?_⟩
    push_cast; ring
theorem count : (Finset.Icc (1:ℤ) 91).card=91 := by decide
theorem index_injective : Function.Injective (fun m : ℤ => (m:ℚ)/92) := by
  intro a b h
  have h' : (a:ℚ)=(b:ℚ) := by linarith
  exact_mod_cast h'
#print axioms index_injective
#print axioms classify
#print axioms count
end LeanMathProofs.Range1351_1400.N1375
