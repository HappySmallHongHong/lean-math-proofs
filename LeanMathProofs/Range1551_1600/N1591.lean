import Mathlib

namespace LeanMathProofs.Range1551_1600.N1591

/-- State after one 2-forward, left-turn and 4-forward sequence.
Coordinates are east, north and direction vector (east/north). -/
def step (s : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (s.1 + 2*s.2.2.1 - 4*s.2.2.2,
   s.2.1 + 2*s.2.2.2 + 4*s.2.2.1,
   -s.2.2.2, s.2.2.1)

def state : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (0,0,0,1)
  | n+1 => step (state n)

theorem step_four (s : ℤ × ℤ × ℤ × ℤ) :
    step (step (step (step s))) = s := by
  rcases s with ⟨x,y,u,v⟩
  unfold step
  congr <;> ring

theorem periodic (n : ℕ) : state (n+4)=state n := by
  change step (step (step (step (state n)))) = state n
  exact step_four _

theorem distance_squared : (state 26).1^2 + (state 26).2.1^2 = 40 := by
  rw [show 26=22+4 by decide, periodic, show 22=18+4 by decide, periodic,
      show 18=14+4 by decide, periodic, show 14=10+4 by decide, periodic,
      show 10=6+4 by decide, periodic, show 6=2+4 by decide, periodic]
  decide

#print axioms step_four
#print axioms periodic
#print axioms distance_squared

end LeanMathProofs.Range1551_1600.N1591
