import Mathlib.Tactic

namespace LeanMathProofs.Range1401_1450.N1443
/-! UKMT Junior Mathematical Olympiad 2019 B2. Positive integer K such that 8000K is a perfect square.
Official problem: https://ukmt.org.uk/wp-content/uploads/2023/08/jmo-2019-q.pdf#page=3 -/
theorem lower (k x : ℕ) (hk : 0<k) (h : x^2=8000*k) : 5≤k := by
  by_contra! hn
  interval_cases k
  · have h1 : x<90 := by by_contra! he; nlinarith
    have h2 : 89<x := by by_contra! he; nlinarith
    omega
  · have h1 : x<127 := by by_contra! he; nlinarith
    have h2 : 126<x := by by_contra! he; nlinarith
    omega
  · have h1 : x<155 := by by_contra! he; nlinarith
    have h2 : 154<x := by by_contra! he; nlinarith
    omega
  · have h1 : x<179 := by by_contra! he; nlinarith
    have h2 : 178<x := by by_contra! he; nlinarith
    omega
theorem attainable : (200:ℕ)^2=8000*5 := by decide
theorem negative : ¬∃ x : ℕ, x^2=8000*4 := by
  rintro ⟨x,h⟩
  have := lower 4 x (by decide) h
  omega
#print axioms lower
#print axioms attainable
#print axioms negative
end LeanMathProofs.Range1401_1450.N1443
