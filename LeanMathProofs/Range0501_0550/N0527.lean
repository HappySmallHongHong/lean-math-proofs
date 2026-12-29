import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0527

theorem exp_bound (n : ℕ) (hn : 2≤n) : n^2+29<7^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2+(k+1)=2+k+1 by omega,show 7^(2+k+1)=7^(2+k)*7 by rw [pow_succ]]
    nlinarith

theorem all_solutions (x y : ℕ) (hx : 0<x) (hy : 0<y) :
    x^2+29=7^x*y+2*x ↔ x=1 ∧ y=4 := by
  constructor
  · intro h
    have hx1 : x=1 := by
      by_contra! hne
      have hb := exp_bound x (by omega)
      have hh : 7^x≤7^x*y := by
        exact Nat.le_mul_of_pos_right _ hy
      omega
    subst x
    norm_num at h ⊢
    omega
  · rintro ⟨rfl,rfl⟩
    decide

#print axioms exp_bound
#print axioms all_solutions
end LeanMathProofs.Range0501_0550.N0527
