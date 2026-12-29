import Mathlib.Tactic
namespace LeanMathProofs.Range0251_0300.N0268
-- a_n is Alice's nth entry, starting at n=0. b_n=2*a_n.
def alice (a : ℤ) (n : ℕ) : ℤ := 45+2^n*(a-45)
def bob (a : ℤ) (n : ℕ) : ℤ := 2*alice a n
private theorem alice_zero (a : ℤ) : alice a 0=a := by simp [alice]
private theorem alice_step (a : ℤ) (n : ℕ) : alice a (n+1)=bob a n-45 := by
  simp [alice,bob,pow_succ]; ring
theorem solution (a : ℤ) (_ha : -100≤a) (_ha' : a≤100) :
    ((∃ n : ℕ, 0<n ∧ alice a n=a) ∨ (∃ n : ℕ, bob a n=a)) ↔
      a=0 ∨ a=30 ∨ a=42 ∨ a=45 := by
  constructor
  · rintro (⟨n,hn,he⟩|⟨n,he⟩)
    · have hp : 1<(2:ℤ)^n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
      have hz : ((2:ℤ)^n-1)*(a-45)=0 := by dsimp [alice] at he; nlinarith
      rcases mul_eq_zero.mp hz with hz|hz <;> omega
    · have hh : ((2:ℤ)^(n+1)-1)*(45-a)=45 := by
        simp only [bob,alice,pow_succ] at he ⊢
        nlinarith
      have hp : 0<(2:ℤ)^(n+1)-1 := by
        have := one_lt_pow₀ (show (1:ℤ)<2 by norm_num) (show n+1≠0 by omega)
        omega
      have ha45 : 0<45-a := by
        by_contra! h
        have := mul_nonpos_of_nonneg_of_nonpos (show 0≤(2:ℤ)^(n+1)-1 by omega) h
        omega
      have hp45 : (2:ℤ)^(n+1)-1≤45 := by
        have := mul_le_mul_of_nonneg_left (show 1≤45-a by omega) (show 0≤(2:ℤ)^(n+1)-1 by omega)
        linarith
      have hn4 : n≤4 := by
        by_contra! hn
        have hm : (2:ℤ)^6≤2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at hm
        omega
      interval_cases n <;> norm_num at hh <;> omega
  · rintro (rfl|rfl|rfl|rfl)
    · exact Or.inr ⟨0,by decide⟩
    · exact Or.inr ⟨1,by decide⟩
    · exact Or.inr ⟨3,by decide⟩
    · exact Or.inl ⟨1,by decide,by decide⟩
#print axioms solution
end LeanMathProofs.Range0251_0300.N0268
