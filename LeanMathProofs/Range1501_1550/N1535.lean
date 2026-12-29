import Mathlib

namespace LeanMathProofs.Range1501_1550.N1535

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Initial terms give seventh and eighth terms 5c+8d and 8c+13d. -/
def dunbar (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | k+2 => dunbar a b k + dunbar a b (k+1)

theorem formulas (a b : ℕ) :
    dunbar a b 6 = 5*a+8*b ∧ dunbar a b 7 = 8*a+13*b := by
  constructor <;> simp [dunbar] <;> ring

theorem finite_candidates : ∀ c d : Fin 21,
  (0<c ∧ c<d ∧ (5*c.val+8*d.val)*(8*c.val+13*d.val)=41440) →
  c.val=8 ∧ d.val=15 := by decide

theorem product_classification (c d : ℕ) (hc : 0<c) (hcd : c<d) :
    (5*c+8*d)*(8*c+13*d)=41440 ↔ c=8 ∧ d=15 := by
  constructor
  · intro hp
    have hd : d < 21 := by
      by_contra! h
      nlinarith
    have hc' : c < 21 := by omega
    exact finite_candidates ⟨c,hc'⟩ ⟨d,hd⟩ ⟨hc,hcd,by simpa using hp⟩
  · rintro ⟨rfl,rfl⟩; decide
#print axioms finite_candidates
#print axioms product_classification

#print axioms formulas

end LeanMathProofs.Range1501_1550.N1535
