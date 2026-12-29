import Mathlib
namespace LeanMathProofs.Range1451_1500.N1491
set_option maxHeartbeats 2000000
-- Lemma 2.7: counts of size 1,2,3 piles in Version B.
def P (a b c : ℕ) : Prop :=
  (a=0 ∧ b=0 ∧ c=0) ∨
  (a%2=0 ∧ 1≤b ∧ c=0) ∨
  (a%2=1 ∧ b%2=1 ∧ c=1) ∨
  (a%2=0 ∧ b%2=1 ∧ 2≤c)

def Move (a b c x y z : ℕ) : Prop :=
  (a=x+1 ∧ b=y ∧ c=z) ∨
  (x=a+1 ∧ b=y+1 ∧ c=z) ∨
  (x=a ∧ y=b+1 ∧ c=z+1) ∨
  (0<a+b+c ∧ x=b ∧ y=c ∧ z=0)

theorem no_P_move (a b c x y z : ℕ) (h : P a b c)
    (hm : Move a b c x y z) : ¬P x y z := by
  unfold P at h ⊢
  unfold Move at hm
  rcases h with h|h|h|h <;> rcases hm with hm|hm|hm|hm <;> omega

theorem N_has_P (a b c : ℕ) (h : ¬P a b c) :
    ∃ x y z, Move a b c x y z ∧ P x y z := by
  by_cases hc0 : c=0
  · by_cases hb0 : b=0
    · refine ⟨b,c,0,?_,?_⟩ <;> unfold Move P at * <;> omega
    · refine ⟨a-1,b,c,?_,?_⟩ <;> unfold Move P at * <;> omega
  · by_cases hbe : b%2=0
    · refine ⟨b,c,0,?_,?_⟩ <;> unfold Move P at * <;> omega
    · by_cases hc1 : c=1
      · refine ⟨a,b+1,c-1,?_,?_⟩ <;> unfold Move P at * <;> omega
      · refine ⟨a-1,b,c,?_,?_⟩ <;> unfold Move P at * <;> omega

theorem outcome_unique (Q : ℕ → ℕ → ℕ → Prop)
    (hQ : ∀ a b c, Q a b c ↔ ∀ x y z, Move a b c x y z → ¬Q x y z) :
    ∀ a b c, Q a b c ↔ P a b c := by
  have H : ∀ n a b c, a+2*b+3*c=n → (Q a b c ↔ P a b c) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b c hn
      rw [hQ]
      constructor
      · intro h
        by_contra hnP
        obtain ⟨x,y,z,hm,hP⟩ := N_has_P a b c hnP
        have hlt : x+2*y+3*z<n := by unfold Move at hm;omega
        exact h x y z hm ((ih _ hlt x y z rfl).mpr hP)
      · intro hp x y z hm hqx
        have hlt : x+2*y+3*z<n := by unfold Move at hm;omega
        exact no_P_move a b c x y z hp hm ((ih _ hlt x y z rfl).mp hqx)
  exact fun a b c=>H _ a b c rfl
#print axioms no_P_move
#print axioms N_has_P
#print axioms outcome_unique
end LeanMathProofs.Range1451_1500.N1491
