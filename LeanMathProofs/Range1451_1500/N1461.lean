import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators

namespace LeanMathProofs.Range1451_1500.N1461
/-! UKMT Junior Mathematical Olympiad 2026 Q6. 3×3 grid orthogonal walks beginning in center, 2n steps and back to center; all distinct walks counted, revisits allowed.
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Paper_2026-2.pdf#page=3 -/
abbrev Cell := Fin 3 × Fin 3
def adj (p q : Cell) : Prop :=
    (p.1=q.1 ∧ (p.2.val+1=q.2.val ∨ q.2.val+1=p.2.val)) ∨
    (p.2=q.2 ∧ (p.1.val+1=q.1.val ∨ q.1.val+1=p.1.val))
instance (p q : Cell) : Decidable (adj p q) := by unfold adj; infer_instance
def center : Cell := (1,1)
def ways : ℕ → Cell → ℕ
 | 0,p => if p=center then 1 else 0
 | n+1,p => ∑ q : Cell, if adj p q then ways n q else 0
def evenPattern (c k : ℕ) (p : Cell) : ℕ :=
    if p=center then c else if p.1≠1 ∧ p.2≠1 then k else 0
theorem pattern_zero (p : Cell) : ways 0 p=evenPattern 1 0 p := by
  rcases p with ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide
theorem two_steps (n c k : ℕ) (h : ∀ p, ways n p=evenPattern c k p) (p : Cell) :
    ways (n+2) p=evenPattern (4*c+8*k) (2*c+4*k) p := by
  rcases p with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [ways,Fintype.sum_prod_type,Fin.sum_univ_three,adj,center,evenPattern,h] <;> omega
theorem first_pair (p : Cell) : ways 2 p=evenPattern 4 2 p := by
  simpa using two_steps 0 1 0 pattern_zero p
theorem general (n : ℕ) (p : Cell) :
    ways (2*(n+1)) p=evenPattern (4*8^n) (2*8^n) p := by
  induction n generalizing p with
  | zero => simpa using first_pair p
  | succ n ih =>
    have he : 2*(n+1+1)=2*(n+1)+2 := by omega
    rw [he,two_steps _ _ _ ih]
    congr 1 <;> rw [pow_succ] <;> ring
theorem count (n : ℕ) (hn : 0<n) : ways (2*n) center=4*8^(n-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  simpa [evenPattern] using general k center
theorem sanity : ways 0 center=1 ∧ ways 2 center=4 ∧ ways 4 center=32 := by decide
#print axioms pattern_zero
#print axioms two_steps
#print axioms first_pair
#print axioms general
#print axioms count
#print axioms sanity
end LeanMathProofs.Range1451_1500.N1461
