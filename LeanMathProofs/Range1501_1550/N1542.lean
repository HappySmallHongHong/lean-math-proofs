import Mathlib

namespace LeanMathProofs.Range1501_1550.N1542

/-- General family, parametrized by k≥1, of three different square decompositions. -/
def m (k : ℕ) : ℕ := 4*k^3+12*k^2+12*k+3
def x (k : ℕ) : ℕ := 2*k^2+6*k+4
def y (k : ℕ) : ℕ := 2*k^2+4*k+3
def z (k : ℕ) : ℕ := 2*k^2+2*k

theorem family (k : ℕ) (hk : 1≤k) :
  0 < m k ∧ 0 < x k ∧ 0 < y k ∧ 0 < z k ∧
  m k^2+x k^2=(m k+1)^2+y k^2 ∧
  (m k+1)^2+y k^2=(m k+2)^2+z k^2 := by
  unfold m x y z
  refine ⟨by positivity,by positivity,by positivity,by positivity,?_ ,?_⟩ <;> ring

def Sorensen (s : ℕ) : Prop := ∃ m x y z : ℕ,
  0 < m ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
  s=m^2+x^2 ∧ s=(m+1)^2+y^2 ∧ s=(m+2)^2+z^2

theorem examples : Sorensen 1105 ∧ Sorensen 12025 := by
  constructor
  · exact ⟨31,12,9,4,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨107,24,19,12,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
#print axioms family
#print axioms examples

end LeanMathProofs.Range1501_1550.N1542
