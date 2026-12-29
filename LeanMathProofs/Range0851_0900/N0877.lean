import Mathlib.Tactic
/-! COMC 2020 B1 p.4 https://cms.math.ca/wp-content/uploads/2024/06/comc2020-official-solutions-en.pdf#page=4. -/
namespace LeanMathProofs.Range0851_0900.N0877
def Good (a b c d e f : ℕ) : Prop :=
  0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ a+b=10 ∧ e+f=44
theorem upper (a b c d e f : ℕ) (h : Good a b c d e f) :
    ((a+b+c+d+e+f : ℕ):ℚ)/6≤31/2 := by
  rcases h with ⟨ha,hab,hbc,hcd,hde,hef,h1,h2⟩
  have hs : a+b+c+d+e+f≤93 := by omega
  have hsq : ((a+b+c+d+e+f : ℕ):ℚ)≤93 := by exact_mod_cast hs
  linarith
theorem attained : Good 4 6 19 20 21 23 ∧ ((4+6+19+20+21+23:ℚ)/6)=31/2 := by
  norm_num [Good]
#print axioms upper
#print axioms attained
end LeanMathProofs.Range0851_0900.N0877
