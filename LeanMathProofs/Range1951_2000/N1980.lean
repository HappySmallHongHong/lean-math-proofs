import Mathlib
/-! Dao–Kasian–Mirabi, INTEGERS26 (2026) A131, Example1 and Lemmas1–2 pp4–5. Exact limited scope: Explicit recursive prime/exponent tree, exact cumulative prime-level union for appended disjoint prime-factor lists (union identity proved abstractly even without disjointness). Indicator multiplicativity under this representation, and exact source 995328=2^12·3^5 with level sets {2,3},{2,3,5},{2}. No general theorem bridging Nat.factorization to this tree claimed. -/
namespace LeanMathProofs.Range1951_2000.N1980

-- Recursive levels use an explicit prime/exponent tree obtained from the input factorization.
inductive Mosaic where
| leaf
| node (p:ℕ) (e:Mosaic) (rest:Mosaic)
deriving DecidableEq
def levels : ℕ → Mosaic → Finset ℕ
| 0,_ => ∅
| _,.leaf => ∅
| n+1,.node p e r => insert p (levels n e ∪ levels (n+1) r)
def merge : Mosaic → Mosaic → Mosaic
| .leaf,b => b
| .node p e r,b => .node p e (merge r b)
def exactLevel : ℕ → Mosaic → Finset ℕ
| 0,_ => ∅
| _,.leaf => ∅
| 1,.node p _ r => insert p (exactLevel 1 r)
| n+2,.node _ e r => exactLevel (n+1) e ∪ exactLevel (n+2) r
theorem union_levels (n:ℕ) (a b:Mosaic) : levels n (merge a b)= levels n a∪levels n b := by
  induction a generalizing n with
  | leaf => cases n <;> simp [merge,levels]
  | node p e r ihe ihr => cases n with
    | zero => simp [levels]
    | succ n => simp [merge,levels,ihr,Finset.union_assoc]
def indicator (n : ℕ) (m : Mosaic) (s : Finset ℕ) : ℕ := if Disjoint (levels n m) s then 1 else 0
theorem multiplicative (n:ℕ) (a b:Mosaic) (s:Finset ℕ) :
 indicator n (merge a b) s=indicator n a s*indicator n b s := by
  simp only [indicator,union_levels,Finset.disjoint_union_left];by_cases ha:Disjoint (levels n a) s <;>
  by_cases hb:Disjoint (levels n b) s <;> simp [ha,hb]
def one := Mosaic.leaf
def two := Mosaic.node 2 one one
def three := Mosaic.node 3 one one
def five := Mosaic.node 5 one one
def exp12 := Mosaic.node 2 two three
def source995328 := Mosaic.node 2 exp12 (Mosaic.node 3 five one)
theorem source_exact_levels : exactLevel 1 source995328={2,3} ∧ exactLevel 2 source995328={2,3,5} ∧ exactLevel 3 source995328={2} := by decide
theorem source_example : (2:ℕ)^12*3^5=995328 ∧ levels 1 source995328={2,3} ∧ levels 2 source995328={2,3,5} ∧ levels 3 source995328={2,3,5} := by decide

#print axioms LeanMathProofs.Range1951_2000.N1980.union_levels
#print axioms LeanMathProofs.Range1951_2000.N1980.multiplicative
#print axioms LeanMathProofs.Range1951_2000.N1980.source_exact_levels
#print axioms LeanMathProofs.Range1951_2000.N1980.source_example
end LeanMathProofs.Range1951_2000.N1980
