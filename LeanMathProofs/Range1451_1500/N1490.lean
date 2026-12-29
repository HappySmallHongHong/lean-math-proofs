import Mathlib
namespace LeanMathProofs.Range1451_1500.N1490
-- Lemma 3.4 exact vector subtraction game, P positions as stated.
def p (k n : ℕ) : Prop :=
  (2*n ≤ k ∧ (k+n)%3=0) ∨ (k<2*n ∧ (k+2*n)%4=0)

def move (k n l m : ℕ) : Prop :=
  (k=l+1 ∧ n=m) ∨ (k=l+2 ∧ n=m) ∨
  (k=l ∧ n=m+1) ∨ (k=l+1 ∧ n=m+1)

theorem no_p_move (k n l m : ℕ) (hp : p k n) (hm : move k n l m) : ¬p l m := by
  unfold p move at *
  omega

theorem exists_p_move (k n : ℕ) (hp : ¬p k n) :
    ∃ l m, move k n l m ∧ p l m := by
  have h : move k n (k-1) n ∧ p (k-1) n ∨
    move k n (k-2) n ∧ p (k-2) n ∨
    move k n k (n-1) ∧ p k (n-1) ∨
    move k n (k-1) (n-1) ∧ p (k-1) (n-1) := by
    unfold move p at *
    omega
  rcases h with h|h|h|h
  · exact ⟨_,_,h⟩
  · exact ⟨_,_,h⟩
  · exact ⟨_,_,h⟩
  · exact ⟨_,_,h⟩

theorem move_decreases (k n l m : ℕ) (h : move k n l m) : l+m<k+n := by
  unfold move at h; omega

-- An exact characterization by the recursive normal-play invariant.
theorem unique_outcome (P : ℕ → ℕ → Prop)
    (hP : ∀ k n, P k n ↔ ∀ l m, move k n l m → ¬P l m) :
    ∀ k n, P k n ↔ p k n := by
  have HH : ∀ z k n, k+n=z → (P k n ↔ p k n) := by
    intro z
    induction z using Nat.strong_induction_on with
    | h z ih =>
      intro k n hkn
      rw [hP]
      constructor
      · intro hall
        by_contra hnp
        obtain ⟨l,m,hm,hpm⟩ := exists_p_move k n hnp
        have hz : l+m<z := by have := move_decreases k n l m hm;omega
        exact hall l m hm ((ih (l+m) hz l m rfl).mpr hpm)
      · intro hp l m hm hp'
        have hz : l+m<z := by have := move_decreases k n l m hm;omega
        exact no_p_move k n l m hp hm ((ih (l+m) hz l m rfl).mp hp')
  exact fun k n=>HH (k+n) k n rfl
#print axioms no_p_move
#print axioms exists_p_move
#print axioms unique_outcome
#print axioms move_decreases
end LeanMathProofs.Range1451_1500.N1490
