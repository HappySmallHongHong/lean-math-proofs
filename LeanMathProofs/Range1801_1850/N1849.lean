import Mathlib
/-! INTEGERS 26A A13 Theorem 2, p3–4. The exact remove/append trailing ones bijection on partitions in nonincreasing order, represented by a distinct positive prefix; weight identity, inverse, and minimum multiplicity split. -/
namespace LeanMathProofs.Range1801_1850.N1849
def valid (p : List ℕ) : Prop := p.Pairwise (· > ·) ∧ ∀ x ∈ p, 1 ≤ x
def addOnes (k : ℕ) (p : List ℕ) := p ++ List.replicate k 1
theorem weight (k : ℕ) (p : List ℕ) :
    (addOnes k p).sum = p.sum+k := by simp [addOnes,List.sum_append]
theorem inverse (k : ℕ) (p : List ℕ) :
    (addOnes k p).take p.length = p := by simp [addOnes]
theorem tail (k : ℕ) (p : List ℕ) :
    (addOnes k p).drop p.length = List.replicate k 1 := by simp [addOnes]
theorem nonincreasing (k : ℕ) (p : List ℕ) (hp : valid p) :
    (addOnes k p).Pairwise (· ≥ ·) := by
  rw [addOnes,List.pairwise_append]
  refine ⟨hp.1.imp (fun h => Nat.le_of_lt h), ?_, ?_⟩
  · apply List.pairwise_replicate.mpr
    simp
  · intro a ha b hb
    have hb' : b=1 := by simpa using List.eq_of_mem_replicate hb
    simpa [hb'] using hp.2 a ha
theorem count_minimum (k : ℕ) (p : List ℕ) :
    (addOnes k p).count 1 = p.count 1 + k := by simp [addOnes]
theorem unique_prefix (k : ℕ) (p q : List ℕ) :
    addOnes k p = addOnes k q → p=q := by
  intro h
  have hl : p.length=q.length := by
    have z := congrArg List.length h
    simp [addOnes] at z
    omega
  have ht := congrArg (List.take p.length) h
  rw [inverse,hl,inverse] at ht
  exact ht
theorem multiplicity_split (k : ℕ) (p : List ℕ) (hp : valid p) :
    (addOnes k p).count 1=k ∨ (addOnes k p).count 1=k+1 := by
  have hn : p.Nodup := hp.1.imp (fun h=>ne_of_gt h)
  have h := List.nodup_iff_count_le_one.mp hn 1
  rw [count_minimum]
  omega
theorem witness :
    addOnes 2 [7,1] = [7,1,1,1] ∧ (addOnes 2 [5,2]).count 1=2 := by decide
#print axioms LeanMathProofs.Range1801_1850.N1849.weight
#print axioms LeanMathProofs.Range1801_1850.N1849.inverse
#print axioms LeanMathProofs.Range1801_1850.N1849.tail
#print axioms LeanMathProofs.Range1801_1850.N1849.nonincreasing
#print axioms LeanMathProofs.Range1801_1850.N1849.count_minimum
#print axioms LeanMathProofs.Range1801_1850.N1849.unique_prefix
#print axioms LeanMathProofs.Range1801_1850.N1849.multiplicity_split
#print axioms LeanMathProofs.Range1801_1850.N1849.witness
end LeanMathProofs.Range1801_1850.N1849
