import Mathlib

namespace LeanMathProofs.Range1501_1550.N1527

/-- Each accepted numerator uniquely identifies its coprime factor pair. -/
def howell (n : ℕ) : List ℕ :=
  (List.range (n+1)).filter (fun a => decide (0<a ∧ a ∣ n ∧ Nat.Coprime a (n/a)))

theorem numerator_member (n a : ℕ) :
    a ∈ howell n ↔ 0 < a ∧ a ∣ n ∧ Nat.Coprime a (n/a) ∧ a ≤ n := by
  simp only [howell,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

theorem howell_smallest : (howell 30).length = 8 ∧
    ∀ n : Fin 30, 0 < n.val → (howell n.val).length ≤ 4 := by
  decide

#print axioms howell_smallest

#print axioms numerator_member

end LeanMathProofs.Range1501_1550.N1527
