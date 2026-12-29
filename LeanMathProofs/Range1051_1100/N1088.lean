import Mathlib.Tactic
/-! Holshouser and Reiter, A Fraction Problem, Mathematics Competitions
30(1), 2017 §12 problem 4, pp41–42.
https://www.wfnmc.org/Journal%202017%201.pdf#page=47
Decimal concatenation represented by powers 10^k and 10^l, suffix lengths k,l.
-/
namespace LeanMathProofs.Range1051_1100.N1088

theorem equality_criterion (a b c d : ℕ) (ha:0<a) (hb:0<b)
    (_hc:0<c) (_hd:0<d) (h:a*d=b*c) (k l : ℕ) :
    (a*10^k+c)*b=(b*10^l+d)*a ↔ k=l := by
  constructor
  · intro he
    have hpow : a*b*10^k=a*b*10^l := by nlinarith only [he,h]
    have heq : (10:ℕ)^k=10^l := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb) hpow
    exact (pow_right_injective₀ (by decide : (0:ℕ)<10) (by decide : (10:ℕ)≠1)) heq
  · rintro rfl
    nlinarith only [h]

theorem counterexample : (1:ℕ)*10=2*5 ∧ (1*10^1+5)*2 ≠ (2*10^2+10)*1 := by decide
#print axioms equality_criterion
#print axioms counterexample
end LeanMathProofs.Range1051_1100.N1088
