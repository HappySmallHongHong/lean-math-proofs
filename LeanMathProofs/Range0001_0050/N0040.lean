import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Data.Real.Basic

namespace LeanMathProofs.Range0001_0050.N0040
noncomputable section
open Classical
noncomputable def score (l : List ℝ) : ℝ :=
  match l with
  | [x,y,z,w] => x*y+z*w
  | _ => 0

noncomputable def values (a b c d : ℝ) : Finset ℝ :=
  by
  classical
  exact ([a,b,c,d].permutations'.map score).toFinset

theorem values_eq (a b c d : ℝ) :
    values a b c d = {a*b+c*d,a*c+b*d,a*d+b*c} := by
  classical
  ext t
  simp [values, score, List.permutations', List.permutations'Aux, mul_comm, add_comm]
  tauto

theorem solution (a b c d : ℝ)
    (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    (values a b c d).card = 3 := by
  have h1 : a*b+c*d ≠ a*c+b*d := by
    intro h
    have hh : (a-d)*(b-c)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh | hh
    · exact had (sub_eq_zero.mp hh)
    · exact hbc (sub_eq_zero.mp hh)
  have h2 : a*b+c*d ≠ a*d+b*c := by
    intro h
    have hh : (a-c)*(b-d)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh | hh
    · exact hac (sub_eq_zero.mp hh)
    · exact hbd (sub_eq_zero.mp hh)
  have h3 : a*c+b*d ≠ a*d+b*c := by
    intro h
    have hh : (a-b)*(c-d)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh | hh
    · exact hab (sub_eq_zero.mp hh)
    · exact hcd (sub_eq_zero.mp hh)
  rw [values_eq]
  simp [h1,h2,h3, Finset.card_insert_of_not_mem]

end
end LeanMathProofs.Range0001_0050.N0040
#print axioms LeanMathProofs.Range0001_0050.N0040.values_eq
#print axioms LeanMathProofs.Range0001_0050.N0040.solution
