import Mathlib.Tactic
namespace LeanMathProofs.Range0301_0350.N0327
-- Reach k m n means the two bags can be emptied by removing equal numbers
-- or multiplying one bag's count by k, in a finite number of moves.
inductive Reach (k : ℕ) : ℕ → ℕ → Prop
  | done : Reach k 0 0
  | remove (m n r : ℕ) : Reach k m n → Reach k (m+r) (n+r)
  | left (m n : ℕ) : Reach k (k*m) n → Reach k m n
  | right (m n : ℕ) : Reach k m (k*n) → Reach k m n
private theorem swap {k m n : ℕ} (h : Reach k m n) : Reach k n m := by
  induction h with
  | done => exact .done
  | remove m n r h ih => exact .remove n m r ih
  | left m n h ih => exact .right n m ih
  | right m n h ih => exact .left n m ih
private theorem reach_double (m n : ℕ) (hm : 0<m) (hmn : m≤n) : Reach 2 m n := by
  by_cases he : n≤2*m
  · let r := 2*m-n
    let t := n-m
    have hm' : m=t+r := by dsimp [t,r]; omega
    have hn' : n=2*t+r := by dsimp [t,r]; omega
    have h : Reach 2 t (2*t) := .left t (2*t) (by simpa using Reach.remove 0 0 (2*t) Reach.done)
    rw [hm',hn']
    exact .remove _ _ _ h
  · apply Reach.left
    exact reach_double (2*m) n (by omega) (by omega)
termination_by n-m
decreasing_by omega
private theorem equal_parity {m n : ℕ} (h : Reach 3 m n) : m%2=n%2 := by
  induction h with
  | done => rfl
  | remove m n r h ih => omega
  | left m n h ih => omega
  | right m n h ih => omega
theorem solution :
    (∀ m n : ℕ, 0<m → 0<n → Reach 2 m n) ∧
    ¬(∀ m n : ℕ, 0<m → 0<n → Reach 3 m n) := by
  constructor
  · intro m n hm hn
    rcases le_total m n with h|h
    · exact reach_double m n hm h
    · exact swap (reach_double n m hn h)
  · intro h
    have hh := equal_parity (h 1 2 (by decide) (by decide))
    omega
#print axioms solution
end LeanMathProofs.Range0301_0350.N0327
