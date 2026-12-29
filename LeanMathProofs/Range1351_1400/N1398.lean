import Mathlib.Tactic
namespace LeanMathProofs.Range1351_1400.N1398
-- Roettger and Williams, INTEGERS 26 (2026), A130, Lemma 2, for recurrence and prime.
theorem solution (p P1 P2 P3 : ℤ) (T : ℕ→ℤ) (hp : Prime p)
    (h : ∀ n,T (n+3)=P1*T (n+2)-P2*T (n+1)+P3*T n)
    (h1 : ¬p∣T 1) (h2 : ¬p∣P1*T 2) (hP2 : p∣P2) (hP3 : p∣P3) :
    ∀ n, 0<n → ¬p∣T n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H
    by_cases ha : n=1
    · exact h1 (ha ▸ H)
    by_cases hb : n=2
    · exact h2 (dvd_mul_of_dvd_right (hb ▸ H) _)
    have hc : n≥3 := by omega
    let k:=n-3
    have hkn : k+3=n := by dsimp [k];omega
    rw [←hkn,h k] at H
    have H' : p∣P1*T (k+2) := by
      have HH := dvd_sub (dvd_add H (dvd_mul_of_dvd_left hP2 (T (k+1)))) (dvd_mul_of_dvd_left hP3 (T k))
      convert HH using 1;ring
    rcases hp.dvd_mul.mp H' with H1|H2
    · exact h2 (dvd_mul_of_dvd_left H1 _)
    · exact ih (k+2) (by omega) (by omega) H2
#print axioms solution
end LeanMathProofs.Range1351_1400.N1398
