import Mathlib
namespace LeanMathProofs.Range1601_1650.N1619
/- Fredlina et al., EJGTA 2026, Lemma 3.1 proof: circular offset
arithmetics and exact diameter criterion for a conditional shortcut model.
No assertion about which permutations satisfy that shortcut. -/
def offset (n a b : ℕ) : ℕ := min (max a b - min a b) (n - (max a b - min a b))
def crossDistance (n a b : ℕ) (shortcut : Bool) : ℕ :=
  offset n a b + if shortcut then 0 else 1

theorem offset_bound (n a b : ℕ) : offset n a b ≤ n / 2 := by
  unfold offset
  omega

theorem cross_maximum_criterion (n a b : ℕ) (shortcut : Bool) :
    crossDistance n a b shortcut ≤ n/2 + 1 ∧
    (crossDistance n a b shortcut = n/2+1 ↔ offset n a b = n/2 ∧ shortcut = false) := by
  have h := offset_bound n a b
  cases shortcut <;> simp [crossDistance] <;> omega

theorem antipodal_offset (n : ℕ) : offset n 0 (n/2) = n/2 := by
  unfold offset
  omega

#print axioms offset_bound
#print axioms cross_maximum_criterion
#print axioms antipodal_offset
end LeanMathProofs.Range1601_1650.N1619
