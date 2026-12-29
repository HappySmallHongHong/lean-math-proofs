import Mathlib

namespace LeanMathProofs.Range1601_1650.N1611

/- Kozerenko, DML18 (2026), Proposition 3.1 even-triameter spider
construction. Encode each point by leg and distance from the common
center; prove the pair and triple maxima in this explicit distance model.
The graph-theoretic realization via paths is not separately constructed. -/

def leg (a b c : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then a else if i = 1 then b else c

def dist (x y : Fin 3 × ℕ) : ℕ :=
  if x.1 = y.1 then max x.2 y.2 - min x.2 y.2 else x.2+y.2

theorem pair_bound (a b c : ℕ) (hab : b ≤ a) (hbc : c ≤ b)
    (x y : Fin 3 × ℕ)
    (hx : x.2 ≤ leg a b c x.1) (hy : y.2 ≤ leg a b c y.1) :
    dist x y ≤ a+b := by
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  fin_cases i <;> fin_cases j <;> simp [dist,leg] at * <;> omega

theorem triple_bound (a b c : ℕ) (x y z : Fin 3 × ℕ)
    (hx : x.2 ≤ leg a b c x.1) (hy : y.2 ≤ leg a b c y.1)
    (hz : z.2 ≤ leg a b c z.1) :
    dist x y+dist y z+dist z x ≤ 2*(a+b+c) := by
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  rcases z with ⟨k,u⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [dist,leg] at * <;> omega

theorem extrema (a b c : ℕ) :
    dist (0,a) (1,b) = a+b ∧
    dist (0,a) (1,b)+dist (1,b) (2,c)+dist (2,c) (0,a) = 2*(a+b+c) := by
  simp [dist]
  omega

theorem even_spider_parameters (d t : ℕ) (ht : t%2 = 0)
    (h1 : 2*d ≤ t) (h2 : t ≤ 3*d) :
    ∃ a b c : ℕ, b ≤ a ∧ c ≤ b ∧ a+b=d ∧ 2*(a+b+c)=t := by
  refine ⟨(d+1)/2,d/2,t/2-d,?_,?_,?_,?_⟩ <;> omega

#print axioms pair_bound
#print axioms triple_bound
#print axioms extrema
#print axioms even_spider_parameters
end LeanMathProofs.Range1601_1650.N1611
