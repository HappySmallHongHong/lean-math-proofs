import Mathlib

namespace LeanMathProofs.Range1551_1600.N1593

def total (a b c : ℕ) :=
  (700000+10000*a+6000+100*b+50+c)+
  (200000+10000*b+9000+100*c+50+a)+
  (700000+10000*c+1000+100*a+60+b)

theorem criterion (a b c : Fin 10) :
    36 ∣ total a.val b.val c.val ↔ a.val+b.val+c.val=8 ∨ a.val+b.val+c.val=20 := by
  have h : total a.val b.val c.val = 10101 * (160+a.val+b.val+c.val) := by
    unfold total
    ring
  rw [h, Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
  norm_num
  omega

def byFirst (a : Fin 10) := ∑ b : Fin 10, ∑ c : Fin 10,
  if a.val+b.val+c.val=8 ∨ a.val+b.val+c.val=20 then (1:ℕ) else 0

theorem count_first (a : Fin 10) : byFirst a = if a=0 then 9 else 8 := by
  fin_cases a <;> decide

theorem count : (∑ a : Fin 10, byFirst a) = 81 := by
  simp_rw [count_first]
  decide

theorem original_count : (∑ a : Fin 10, ∑ b : Fin 10, ∑ c : Fin 10,
    if 36 ∣ total a.val b.val c.val then (1:ℕ) else 0) = 81 := by
  simp_rw [criterion]
  exact count

#print axioms original_count
#print axioms criterion
#print axioms count_first
#print axioms count

end LeanMathProofs.Range1551_1600.N1593
