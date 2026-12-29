import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Lattice

namespace LeanMathProofs.Range1301_1350.N1334
/-! UKMT Maclaurin2023 question 6. For positive m,n, infinitely many positive integer triples x^(mn+1)=y^m+z^n.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Maclaurin_2023_Paper-3.pdf#page=3 -/
theorem construct (m n t : ℕ) :
    let x:=t^m+1
    x^(m*n+1)=(x^n*t)^m+(x^m)^n := by
  dsimp
  rw [pow_succ,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n m]
  ring
theorem arbitrarily_large (m n : ℕ) (hm : 0<m) (_hn : 0<n) (K : ℕ) :
    ∃ x y z : ℕ, K<x ∧ 0<y ∧ 0<z ∧ x^(m*n+1)=y^m+z^n := by
  let t:=K+1
  let x:=t^m+1
  have ht : 0<t := by dsimp [t]; omega
  have hx : 0<x := by dsimp [x]; positivity
  have htp : t≤t^m := by
    cases m with
    | zero => omega
    | succ m => rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos ht)
  refine ⟨x,x^n*t,x^m,by dsimp [x,t] at *; omega,by positivity,by positivity,?_⟩
  exact construct m n t
def solutionSet (m n : ℕ) : Set (ℕ × ℕ × ℕ) :=
    {p | 0<p.1 ∧ 0<p.2.1 ∧ 0<p.2.2 ∧ p.1^(m*n+1)=p.2.1^m+p.2.2^n}
theorem infinite_solutions (m n : ℕ) (hm : 0<m) (hn : 0<n) :
    (solutionSet m n).Infinite := by
  intro hf
  have hi := hf.image (fun p => p.1)
  obtain ⟨K,hK⟩ := hi.bddAbove
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := arbitrarily_large m n hm hn K
  have hxp : 0<x := by omega
  have hmem : x∈(fun p : ℕ × ℕ × ℕ => p.1) '' solutionSet m n :=
    ⟨(x,y,z),⟨hxp,hy,hz,he⟩,rfl⟩
  exact (not_le_of_gt hx) (hK hmem)
#print axioms infinite_solutions
#print axioms construct
#print axioms arbitrarily_large
end LeanMathProofs.Range1301_1350.N1334
