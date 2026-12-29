import Mathlib

namespace LeanMathProofs.Range1551_1600.N1598

def sorrol (a b c d e : ℕ) : Prop :=
  0<a ∧ a≤9 ∧ 0<b ∧ b≤9 ∧ 0<c ∧ c≤9 ∧ 0<d ∧ d≤9 ∧ 0<e ∧ e≤9 ∧
    a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e ∧
    5 ∣ 100*a+10*b+c ∧ 3 ∣ 100*b+10*c+d ∧ 11 ∣ 100*c+10*d+e

def num (a b c d e : ℕ) := 10000*a+1000*b+100*c+10*d+e

set_option maxHeartbeats 2000000 in
theorem bounds (a b c d e : ℕ) (h : sorrol a b c d e) :
    12583 ≤ num a b c d e ∧ num a b c d e ≤ 97561 := by
  unfold sorrol at h
  obtain ⟨ha,ha',hb,hb',hc,hc',hd,hd',he,he',hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde,h5,h3,h11⟩ := h
  unfold num
  have hc5 : c=5 := by omega
  subst c
  interval_cases d <;> interval_cases e <;> omega

theorem attained : sorrol 1 2 5 8 3 ∧ sorrol 9 7 5 6 1 ∧
    num 9 7 5 6 1 - num 1 2 5 8 3 = 84978 := by norm_num [sorrol, num, Nat.dvd_iff_mod_eq_zero]

#print axioms bounds
#print axioms attained

end LeanMathProofs.Range1551_1600.N1598
