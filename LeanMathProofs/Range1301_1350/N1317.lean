import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1317
/-! UKMT Hamilton2023 question 2. Positive integers a>b. A% of B% of A differs from B% of A% of B by 0.003; product equation a*b*(a−b)=30.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Hamilton_2023_Paper.pdf#page=3 -/
theorem classify (a b : ℕ) (hb : 0<b) (hab : b<a) :
    a*b*(a-b)=30 ↔
    (a=5 ∧ (b=2 ∨ b=3)) ∨ (a=6 ∧ (b=1 ∨ b=5)) := by
  constructor
  · intro h
    have hb1 : 1≤b := by omega
    have hd : 1≤a-b := by omega
    have h1 : a ≤ a*b := Nat.le_mul_of_pos_right _ hb
    have h2 : a*b ≤ a*b*(a-b) := Nat.le_mul_of_pos_right _ (by omega)
    have ha : a≤30 := by omega
    have habound : a≤6 := by
      have hz : (a:ℤ)*(b:ℤ)*((a:ℤ)-b)=30 := by
        have hcast := congrArg (fun x : ℕ => (x:ℤ)) h
        push_cast [Nat.cast_sub (Nat.le_of_lt hab)] at hcast
        exact hcast
      have hbz : (1:ℤ)≤b := by exact_mod_cast hb1
      have hdz : (1:ℤ)≤(a:ℤ)-b := by omega
      have hz1 : 0≤((b:ℤ)-1)*((a:ℤ)-b-1) := mul_nonneg (by omega) (by omega)
      have hz2 : (a:ℤ)-1≤b*((a:ℤ)-b) := by nlinarith only [hz1]
      have hza : (a:ℤ)*((a:ℤ)-1)≤30 := by
        have hh := mul_le_mul_of_nonneg_left hz2 (show 0≤(a:ℤ) by positivity)
        nlinarith only [hh,hz]
      by_contra hbad
      have ha7 : (7:ℤ)≤a := by omega
      have hh := mul_nonneg (show 0≤(a:ℤ)-7 by omega) (show 0≤(a:ℤ)+6 by omega)
      nlinarith only [hza,hh]
    have hbnd' : b≤5 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at *
  · rintro (⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl)⟩) <;> norm_num
#print axioms classify
end LeanMathProofs.Range1301_1350.N1317
