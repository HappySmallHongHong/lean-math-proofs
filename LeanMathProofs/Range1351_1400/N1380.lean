import Mathlib.Tactic
import Mathlib.Data.Int.Interval

namespace LeanMathProofs.Range1351_1400.N1380
/-! UKMT Maclaurin2024 Q2. Unordered distinct integers m<n in [−100,100] with m+n>mn.
Official problem: https://ukmt.org.uk/wp-content/uploads/2024/03/Maclaurin-Mathematical-Olympiad-2024-Question-Paper-1.pdf#page=3 -/
theorem classify (m n : ℤ) (hmn : m<n) :
    m+n>m*n ↔ m≤1 ∧ 1≤n := by
  constructor
  · intro h
    constructor
    · by_contra! hh
      have ha := mul_pos (show 0<m-1 by omega) (show 0<n-1 by omega)
      nlinarith only [ha,h]
    · by_contra! hh
      have ha := mul_pos (show 0<1-m by omega) (show 0<1-n by omega)
      nlinarith only [ha,h]
  · rintro ⟨hm,hn⟩
    have ha := mul_nonpos_of_nonpos_of_nonneg (show m-1≤0 by omega) (show 0≤n-1 by omega)
    nlinarith only [ha]
def low : Finset (ℤ × ℤ) := (Finset.Icc (-100:ℤ) 0).product (Finset.Icc (1:ℤ) 100)
def edge : Finset (ℤ × ℤ) := ({1}:Finset ℤ).product (Finset.Icc (2:ℤ) 100)
def choices := low ∪ edge
theorem membership (m n : ℤ) :
    (m,n)∈choices ↔ -100≤m ∧ m<n ∧ n≤100 ∧ m+n>m*n := by
  simp [choices,low,edge,Finset.mem_Icc]
  constructor
  · rintro (⟨⟨hm,hm'⟩,⟨hn,hn'⟩⟩|⟨⟨hn,hn'⟩,rfl⟩)
    · exact ⟨hm,by omega,hn',(classify m n (by omega)).2 ⟨by omega,hn⟩⟩
    · exact ⟨by omega,by omega,hn',(classify 1 n (by omega)).2 ⟨by omega,by omega⟩⟩
  · rintro ⟨hm,hmn,hn,h⟩
    have hc := (classify m n hmn).1 h
    omega
set_option maxRecDepth 10000 in
theorem count : choices.card=10199 := by
  have hd : Disjoint low edge := by
    rw [Finset.disjoint_left]
    rintro ⟨m,n⟩ hm hn
    simp [low,edge,Finset.mem_Icc] at hm hn
    omega
  rw [choices,Finset.card_union_of_disjoint hd]
  norm_num [low,edge,Int.card_Icc]
  decide
#print axioms classify
#print axioms membership
#print axioms count
end LeanMathProofs.Range1351_1400.N1380
