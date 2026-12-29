import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0641

inductive Sister
  | antonia | dara | tosia
  deriving DecidableEq, Fintype

def permitted (speaker : Sister) (statement : Prop) : Prop :=
  (speaker = Sister.antonia → statement) ∧ (speaker = Sister.dara → ¬ statement)

theorem late_sister (late a b : Sister) (hla : late≠a) (hlb : late≠b) (hab : a≠b)
    (h0 : permitted late (late=Sister.tosia))
    (h1 : permitted a (late=Sister.antonia)) (h2 : permitted b (late=Sister.dara)) :
    late=Sister.dara := by
  cases late <;> cases a <;> cases b <;> simp_all [permitted]

theorem consistent :
    permitted Sister.dara (Sister.dara=Sister.tosia) ∧
    permitted Sister.tosia (Sister.dara=Sister.antonia) ∧
    permitted Sister.antonia (Sister.dara=Sister.dara)  := by simp [permitted]

#print axioms late_sister
#print axioms consistent
end LeanMathProofs.Range0601_0650.N0641
