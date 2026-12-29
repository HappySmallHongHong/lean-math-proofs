import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
/-! CEMC 2025 Fryer Q4(c). Every lattice boundary point appears exactly
once. Enumerate each unordered triple of distinct point identities by
increasing list index. Twice triangle area is the absolute determinant;
collinear triples contribute zero, hence do not change the sum. -/
namespace LeanMathProofs.Range0701_0750.N0717
def points : List (ℕ × ℕ) :=
  ((List.range 8).map fun x => (x,0)) ++
  [(1,2),(8,2)] ++ ((List.range 8).map fun x => (x+2,4))
def perimeter (x y : ℕ) : Prop :=
  y≤4 ∧ y≤2*x ∧ 2*x≤y+14 ∧ (y=0 ∨ y=4 ∨ y=2*x ∨ 2*x=y+14)
theorem perimeter_exact (x y : ℕ) : (x,y)∈points ↔ perimeter x y := by
  have hb : points.all (fun p => decide (p.1≤9 ∧ p.2≤4)) = true := by decide
  have hb' (h : (x,y)∈points) : x≤9 ∧ y≤4 := by
    exact of_decide_eq_true (List.all_eq_true.mp hb (x,y) h)
  by_cases hx : x≤9
  · by_cases hy : y≤4
    · interval_cases x <;> interval_cases y <;> unfold perimeter <;> decide
    · constructor
      · intro h
        exact False.elim (hy (hb' h).2)
      · intro h
        exact False.elim (hy h.1)
  · constructor
    · intro h
      exact False.elim (hx (hb' h).1)
    · intro h
      unfold perimeter at h
      omega
theorem nodup : points.Nodup := by decide
theorem point_count : points.length=18 := by decide
def triples : List (ℕ × ℕ × ℕ) :=
  ((List.range points.length).product ((List.range points.length).product (List.range points.length))).filter
    fun t => decide (t.1<t.2.1 ∧ t.2.1<t.2.2)
theorem triples_exact (i j k : ℕ) : (i,j,k)∈triples ↔
    i<points.length ∧ j<points.length ∧ k<points.length ∧ i<j ∧ j<k := by
  simp [triples,and_assoc,and_comm,and_left_comm]
theorem triples_nodup : triples.Nodup := by
  unfold triples
  exact (List.Nodup.product List.nodup_range (List.Nodup.product List.nodup_range List.nodup_range)).filter _
def point (i : ℕ) : ℕ × ℕ := points[i]?.getD (0,0)
def twiceArea (p q r : ℕ × ℕ) : ℕ :=
  Int.natAbs (((q.1:ℤ)-p.1)*((r.2:ℤ)-p.2)-((r.1:ℤ)-p.1)*((q.2:ℤ)-p.2))
def totalTwiceArea : ℕ :=
  (triples.map fun t => twiceArea (point t.1) (point t.2.1) (point t.2.2)).sum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem answer : totalTwiceArea=2*4032 := by decide
#print axioms perimeter_exact
#print axioms nodup
#print axioms point_count
#print axioms triples_exact
#print axioms triples_nodup
#print axioms answer
end LeanMathProofs.Range0701_0750.N0717
