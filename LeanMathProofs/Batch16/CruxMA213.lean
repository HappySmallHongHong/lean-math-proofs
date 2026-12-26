import Mathlib.Tactic
namespace CruxMA213
/-- 19 bags of larger size x and 3 smaller y contain 224 marbles. -/
theorem classification (x y : ℕ) :
    (0<y ∧ y<x ∧ 19*x+3*y=224) ↔ x=11 ∧ y=5 := by omega
#print axioms classification
end CruxMA213
