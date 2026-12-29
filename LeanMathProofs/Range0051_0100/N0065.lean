import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace LeanMathProofs.Range0051_0100.N0065

private theorem sq_mod4 (x : ℕ) : x^2%4=x%2 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0<4)
  interval_cases he : x%4 <;> norm_num [he] <;> omega

private theorem even_square_system (a b c d : ℕ)
    (h1 : b^2=2*a^2+c^2) (h2 : d^2=a^2+2*c^2) :
    a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 := by
  have ha : a^2 ≡ a%2 [MOD 4] := by change a^2%4=(a%2)%4; rw [sq_mod4]; omega
  have hc : c^2 ≡ c%2 [MOD 4] := by change c^2%4=(c%2)%4; rw [sq_mod4]; omega
  have hbmod := ((Nat.ModEq.refl 2).mul ha).add hc
  have hdmod := ha.add ((Nat.ModEq.refl 2).mul hc)
  rw [← h1] at hbmod
  rw [← h2] at hdmod
  change b^2%4=(2*(a%2)+c%2)%4 at hbmod
  change d^2%4=((a%2)+2*(c%2))%4 at hdmod
  rw [sq_mod4] at hbmod hdmod
  omega

private theorem zero_square_system :
    ∀ n a b c d : ℕ, a+c=n → b^2=2*a^2+c^2 → d^2=a^2+2*c^2 → a=0 ∧ c=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c d hn h1 h2
    by_cases hn0 : n=0
    · omega
    · obtain ⟨ha,hb,hc,hd⟩ := even_square_system a b c d h1 h2
      have ha' : a=2*(a/2) := by omega
      have hb' : b=2*(b/2) := by omega
      have hc' : c=2*(c/2) := by omega
      have hd' : d=2*(d/2) := by omega
      have h1' : (2*(b/2))^2=2*(2*(a/2))^2+(2*(c/2))^2 := by
        rw [← hb',← ha',← hc']; exact h1
      have h2' : (2*(d/2))^2=(2*(a/2))^2+2*(2*(c/2))^2 := by
        rw [← hd',← ha',← hc']; exact h2
      have hsmall : a/2+c/2<n := by omega
      have h1'' : (b/2)^2=2*(a/2)^2+(c/2)^2 := by nlinarith
      have h2'' : (d/2)^2=(a/2)^2+2*(c/2)^2 := by nlinarith
      have hz := ih _ hsmall (a/2) (b/2) (c/2) (d/2) rfl h1'' h2''
      omega

/-- Mathematical Reflections 2026, issue 1 Senior S721.
Perfect squares have natural square roots, including zero; m,n are arbitrary integers.
Source: https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-01/mr_1_2026_problems.pdf -/
theorem mr2026_s721 (m n : ℤ) :
    ((∃ a : ℕ, (a:ℤ)^2=m-1) ∧ (∃ b : ℕ, (b:ℤ)^2=n-2) ∧
     (∃ c : ℕ, (c:ℤ)^2=n-2*m) ∧ (∃ d : ℕ, (d:ℤ)^2=2*n-3*m-1)) ↔
    m=1 ∧ n=2 := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩
    have h1z : (b:ℤ)^2=2*(a:ℤ)^2+(c:ℤ)^2 := by linarith
    have h2z : (d:ℤ)^2=(a:ℤ)^2+2*(c:ℤ)^2 := by linarith
    have h1 : b^2=2*a^2+c^2 := by exact_mod_cast h1z
    have h2 : d^2=a^2+2*c^2 := by exact_mod_cast h2z
    obtain ⟨hza,hzc⟩ := zero_square_system (a+c) a b c d rfl h1 h2
    subst a
    subst c
    norm_num at ha hc
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩

#print axioms mr2026_s721
end LeanMathProofs.Range0051_0100.N0065
