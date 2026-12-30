import Mathlib
/-! DML16 35–42 Theorem3.1. Directed Toeplitz graph steps 1,3,6,-2. Exact finite n=6 and 10 non-Hamiltonicity using exhaustive recursive path search with completeness theorem on the path list; no all n congruence claim. -/
namespace LeanMathProofs.Range1851_1900.N1866
def allowed (a b : ℕ) : Bool := b==a+1 || b==a+3 || b==a+6 || a==b+2
def search (n : ℕ) : ℕ → ℕ → List ℕ → Bool
 | 0, v, _ => allowed v 0
 | k+1,v,seen => (List.range n).any fun w =>
      (!seen.contains w) && allowed v w && search n k w (w::seen)
def good (n : ℕ) : ℕ → List ℕ → List ℕ → Prop
 | v,_,[] => allowed v 0=true
 | v,seen,w::ws => w<n ∧ w∉seen ∧ allowed v w=true ∧ good n w (w::seen) ws
theorem completeness (n v : ℕ) (seen xs : List ℕ) (h : good n v seen xs) :
    search n xs.length v seen=true := by
  induction xs generalizing v seen with
  | nil => simpa [good,search] using h
  | cons w ws ih =>
    simp only [good] at h
    simp only [List.length_cons,search,List.any_eq_true]
    refine ⟨w,List.mem_range.mpr h.1,?_⟩
    simp [h.2.1,h.2.2.1,ih w (w::seen) h.2.2.2]
theorem six (xs : List ℕ) (hlen : xs.length=5) : ¬good 6 0 [0] xs := by
  intro h;have z:=completeness 6 0 [0] xs h
  rw [hlen] at z
  have h0 : search 6 5 0 [0]=false := by decide
  rw [h0] at z; contradiction
theorem ten (xs : List ℕ) (hlen : xs.length=9) : ¬good 10 0 [0] xs := by
  intro h;have z:=completeness 10 0 [0] xs h
  rw [hlen] at z
  have h0 : search 10 9 0 [0]=false := by decide
  rw [h0] at z; contradiction
#print axioms LeanMathProofs.Range1851_1900.N1866.completeness
#print axioms LeanMathProofs.Range1851_1900.N1866.six
#print axioms LeanMathProofs.Range1851_1900.N1866.ten
end LeanMathProofs.Range1851_1900.N1866
