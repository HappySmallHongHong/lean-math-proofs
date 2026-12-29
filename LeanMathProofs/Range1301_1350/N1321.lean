import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1321
/-! UKMT Hamilton2024 question 5. Erase distinct coefficients b,c from 1..100 when x²+b*x+c has two integer roots; show full board may be erased by adjacent pairs.
Primary source: https://ukmt.org.uk/wp-content/uploads/2024/03/Hamilton-Mathematical-Olympiad-2024-Question-Paper-1.pdf#page=3 -/
-- Integer solutions may coincide; the source imposes no distinct-root condition.
def Legal (b c : ℕ) : Prop := b≠c ∧ ∃ x y : ℤ,
    x^2+(b:ℤ)*x+c=0 ∧ y^2+(b:ℤ)*y+c=0 ∧
    (∀ z : ℤ, z^2+(b:ℤ)*z+c=0 ↔ z=x ∨ z=y)
theorem legal_pair (k : ℕ) (hk : 1≤k) :
    Legal (2*k) (2*k-1) := by
  have hc : ((2*k-1:ℕ):ℤ) = 2*(k:ℤ)-1 := by omega
  refine ⟨by omega,-1,-(2*(k:ℤ)-1),?_,?_,?_⟩
  · push_cast; rw [hc]; ring
  · push_cast; rw [hc]; ring
  · intro z
    push_cast; rw [hc]
    constructor
    · intro hz
      have hf : (z+1)*(z+2*(k:ℤ)-1)=0 := by nlinarith only [hz]
      rcases mul_eq_zero.mp hf with hh|hh <;> omega
    · rintro (rfl|rfl) <;> ring
def boardPairs : Finset (ℕ × ℕ) := (Finset.Icc 1 50).image (fun k=> (2*k,2*k-1))
theorem coverage (n : ℕ) (hn : 1≤n) (hn' : n≤100) :
    ∃! k : ℕ, 1≤k ∧ k≤50 ∧ (n=2*k ∨ n=2*k-1) := by
  refine ⟨(n+1)/2,by omega,?_⟩
  intro y hy; omega
theorem all_legal (b c : ℕ) (h : (b,c)∈boardPairs) : Legal b c := by
  simp only [boardPairs,Finset.mem_image,Finset.mem_Icc,Prod.mk.injEq] at h
  obtain ⟨k,⟨hk,_⟩,rfl,rfl⟩ := h
  exact legal_pair k hk
#print axioms legal_pair
#print axioms coverage
#print axioms all_legal
end LeanMathProofs.Range1301_1350.N1321
