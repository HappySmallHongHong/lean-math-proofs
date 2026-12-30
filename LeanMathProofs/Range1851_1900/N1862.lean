import Mathlib
/-! Granville INTEGERS26A A12 pp7–8. Exact published bases 15226 and 67419 with primes 7,13,19,31, complete exponent residue coverage mod3 and periodic lift. No prime-distribution claim. -/
namespace LeanMathProofs.Range1851_1900.N1862
theorem period7 (n : ℕ) : (15226 : ZMod 7)^n = (15226 : ZMod 7)^(n%3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add,pow_mul]
  have h : (15226 : ZMod 7)^3=1 := by decide
  rw [h,one_pow,mul_one]
theorem periodic {p : ℕ} (a : ZMod p) (h : a^3=1) (n : ℕ) :
    a^n=a^(n%3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3,pow_add,pow_mul,h,one_pow,mul_one]
theorem residue_cover (m n : Fin 3) :
    (15226 : ZMod 7)^m.val=(67419 : ZMod 7)^n.val ∨
    (15226 : ZMod 13)^m.val=(67419 : ZMod 13)^n.val ∨
    (15226 : ZMod 19)^m.val=(67419 : ZMod 19)^n.val ∨
    (15226 : ZMod 31)^m.val=(67419 : ZMod 31)^n.val := by
  fin_cases m <;> fin_cases n <;> decide
theorem cover (m n : ℕ) :
    (15226 : ZMod 7)^m=(67419 : ZMod 7)^n ∨
    (15226 : ZMod 13)^m=(67419 : ZMod 13)^n ∨
    (15226 : ZMod 19)^m=(67419 : ZMod 19)^n ∨
    (15226 : ZMod 31)^m=(67419 : ZMod 31)^n := by
  rw [periodic _ (by decide : (15226 : ZMod 7)^3=1) m,
      periodic _ (by decide : (67419 : ZMod 7)^3=1) n,
      periodic _ (by decide : (15226 : ZMod 13)^3=1) m,
      periodic _ (by decide : (67419 : ZMod 13)^3=1) n,
      periodic _ (by decide : (15226 : ZMod 19)^3=1) m,
      periodic _ (by decide : (67419 : ZMod 19)^3=1) n,
      periodic _ (by decide : (15226 : ZMod 31)^3=1) m,
      periodic _ (by decide : (67419 : ZMod 31)^3=1) n]
  exact residue_cover ⟨m%3,Nat.mod_lt _ (by decide)⟩ ⟨n%3,Nat.mod_lt _ (by decide)⟩
#print axioms LeanMathProofs.Range1851_1900.N1862.period7
#print axioms LeanMathProofs.Range1851_1900.N1862.periodic
#print axioms LeanMathProofs.Range1851_1900.N1862.residue_cover
#print axioms LeanMathProofs.Range1851_1900.N1862.cover
end LeanMathProofs.Range1851_1900.N1862
