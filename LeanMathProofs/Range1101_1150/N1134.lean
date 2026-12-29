import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC Hypatia 2004 Q3(b): quadrilateral O=(0,0), M=(6,0),
L=(10,t), K=(0,t), t>0; Q=(c,d) interior.
Oriented twice-areas are positive for an interior Q, in the order
QOM,QML,QLK,QKO. Equality of these four cannot occur. -/
namespace LeanMathProofs.Range1101_1150.N1134

theorem no_equal_split (t c d : ℝ) (ht : 0<t) :
    ¬ (6*d=4*d+6*t-t*c ∧ 6*d=10*(t-d) ∧ 6*d=t*c) := by
  rintro ⟨h1,h2,h3⟩
  have hd : d=5*t/8 := by linarith
  linarith

#print axioms no_equal_split
end LeanMathProofs.Range1101_1150.N1134
