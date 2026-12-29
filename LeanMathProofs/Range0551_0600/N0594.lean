import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021FermatContest.html
Q17. Sort the nine distinct positive integers increasingly. The two
smallest total10 and two largest total44. Maximize their mean. -/
namespace LeanMathProofs.Range0551_0600.N0594
def valid (a b c d e f g h i : ℕ) : Prop :=
  0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧ g<h ∧ h<i ∧ a+b=10 ∧ h+i=44
theorem upper (a b c d e f g h i : ℕ) (hv : valid a b c d e f g h i) :
    a+b+c+d+e+f+g+h+i≤144 := by
  unfold valid at hv
  omega
theorem optimum :
    (∃ a b c d e f g h i,valid a b c d e f g h i ∧ a+b+c+d+e+f+g+h+i=144) ∧
    (∀ a b c d e f g h i,valid a b c d e f g h i → a+b+c+d+e+f+g+h+i≤144) := by
  exact ⟨⟨4,6,16,17,18,19,20,21,23,by unfold valid; decide,by decide⟩,upper⟩
theorem average : (144:ℚ)/9=16 := by norm_num
#print axioms upper
#print axioms optimum
#print axioms average
end LeanMathProofs.Range0551_0600.N0594
