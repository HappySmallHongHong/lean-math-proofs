import Mathlib.Tactic
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1971
open BigOperators

/-! UKMT Mathematical Olympiad for Girls 2026 Q1, complete area relations and integral layouts. -/
theorem area_product (x y z t:ℝ) : (x*z)*(y*t)=(y*z)*(x*t) := by ring
theorem part_a (D:ℝ) (h:8*D=4*12) : D=6 := by linarith
theorem part_b (C:ℝ) (h:(15/2)*26=(13/2)*C) : C=30 := by linarith
theorem part_c (A B C D:ℝ) (hB:B≠0) (h:A*D=B*C) : C=A*D/B := by apply (eq_div_iff hB).2; nlinarith
theorem part_d (x y z t:ℕ) (_hx:0<x) (hy:0<y) (_hz:0<z) (_ht:0<t)
 (h1:x*z=8) (h2:y*z=4) (_h3:x*t=12) (h4:y*t=6) :
 2*(x+y+z+t)=22∨2*(x+y+z+t)=26 := by
 have yz:y≤4 := Nat.le_of_dvd (by decide) ⟨z,h2.symm⟩
 have hydiv:y∣4 := ⟨z,h2.symm⟩
 have hy':y=1∨y=2∨y=4 := by
  interval_cases y <;> norm_num at hydiv ⊢
 rcases hy' with rfl|rfl|rfl
 · have hz4:z=4:=by omega
   have ht6:t=6:=by omega
   rw [hz4] at h1
   omega
 · have hz2:z=2:=by omega
   have ht3:t=3:=by omega
   rw [hz2] at h1
   omega
 · omega
theorem witnesses : (4:ℕ)*2=8 ∧ 2*2=4 ∧ 4*3=12 ∧ 2*3=6 ∧ 2*(4+2+2+3)=22 ∧ 2*4=8 ∧ 1*4=4 ∧ 2*6=12 ∧ 1*6=6 ∧ 2*(2+1+4+6)=26 := by decide
#print axioms area_product
#print axioms part_a
#print axioms part_b
#print axioms part_c
#print axioms part_d
#print axioms witnesses
end LeanMathProofs.Range1951_2000.N1971
