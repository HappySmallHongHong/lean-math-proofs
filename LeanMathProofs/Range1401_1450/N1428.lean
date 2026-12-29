import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1428

def efficient (f : ℕ → Bool) : Prop := ∀ n, f n ≠ f (n+2)

 theorem four_period (f : ℕ → Bool) (h : efficient f) (n : ℕ) : f (n+4) = f n := by
  have h1 := h n
  have h2 := h (n+2)
  change f (n+2) ≠ f (n+4) at h2
  cases hn : f n <;> cases hm : f (n+2) <;> cases hk : f (n+4) <;> simp_all

 theorem period_four_model : efficient (fun n => decide (n % 4 < 2)) := by
  intro n
  simp only [ne_eq, decide_eq_decide]
  omega

 theorem no_period_two (f : ℕ → Bool) (h : efficient f) : ¬ (∀ n, f (n+2) = f n) := by
  intro hp
  exact h 0 (hp 0).symm

theorem periodic_reduction (f : ℕ → Bool) (h : efficient f) (n : ℕ) :
    f n = f (n%4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · rw [Nat.mod_eq_of_lt hn]
    · have h4 : n-4+4=n := by omega
      have hrec := four_period f h (n-4)
      rw [h4] at hrec
      rw [hrec, ih (n-4) (by omega)]
      congr 1
      omega

theorem cycle_criterion (k : ℕ) :
    (∃ f : ℕ → Bool, efficient f ∧ ∀ n, f (n+k)=f n) ↔ k%4=0 := by
  constructor
  · rintro ⟨f,h,hp⟩
    have h02 := h 0
    have hk0 : f k=f 0 := by simpa using hp 0
    have h2k : f (2*k)=f 0 := by rw [show 2*k=k+k by omega,hp k,hk0]
    have hr := periodic_reduction f h (2*k)
    have hr' := periodic_reduction f h k
    by_contra hn
    by_cases he : k%2=0
    · have hk : k%4=2 := by omega
      rw [hk] at hr'
      exact h02 (hk0.symm.trans hr')
    · have hk : (2*k)%4=2 := by omega
      rw [hk] at hr
      exact h02 (h2k.symm.trans hr)
  · intro hk
    refine ⟨fun n => decide (n%4<2),period_four_model,?_⟩
    intro n
    dsimp
    rw [show (n+k)%4=n%4 by omega]

#print axioms periodic_reduction
#print axioms cycle_criterion
#print axioms four_period
#print axioms period_four_model
#print axioms no_period_two

end LeanMathProofs.Range1401_1450.N1428
