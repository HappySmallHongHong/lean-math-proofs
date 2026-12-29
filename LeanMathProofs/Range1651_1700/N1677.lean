import Mathlib
namespace LeanMathProofs.Range1651_1700.N1677
/- Sugeng et al., EJGTA 14(1) Theorems 1.2 and 2.1: modular irregularity
obstruction at order 2 mod 4, and its windmill specialization n=3m+1.
Explicit total residue sum and handshake congruence. -/
theorem order_two_mod_four_obstruction (k S E q : ℤ)
    (hres : 2*S=(4*k+2)*(4*k+1))
    (hhand : 2*E=S+(4*k+2)*q) : False := by
  have h1 : 2*S=4*(4*k*k+3*k)+2 := by linear_combination hres
  have h2 : 2*E=S+2*((2*k+1)*q) := by linear_combination hhand
  omega

theorem windmill_order_residue (m : ℕ) :
    (3*m+1)%4=2 ↔ m%4=3 := by omega

theorem valid_case_partition (m : ℕ) :
    m%4≠3 ↔ m%4=0 ∨ m%4=2 ∨ m%8=1 ∨ m%8=5 := by omega

#print axioms valid_case_partition
#print axioms order_two_mod_four_obstruction
#print axioms windmill_order_residue
end LeanMathProofs.Range1651_1700.N1677
