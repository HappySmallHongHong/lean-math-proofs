import Mathlib

/- AnsariBradleyEvenScores — NIST Dataplot Ansari-Bradley Scores exact rank scoring pattern
No ties even pooled count 2m, zero-based score min(r+1,2m-r), mirror and pair identity, total m(m+1), complement groups sum, different rank sets witness score2/6. No p-values or sampling claim.
https://itl.nist.gov/div898/software/dataplot/refman2/auxillar/ansarisc.htm -/

namespace LeanMathProofs.Range1751_1800.N1766
open Finset
-- Official NIST Ansari–Bradley scores with no ties, even pooled count 2m.
-- Zero-based index r; score = min(r+1, 2m-r).
def score (m r : ℕ) := min (r+1) (2*m-r)
theorem mirror (m r : ℕ) (hr : r<2*m) : score m (2*m-1-r)=score m r := by
 unfold score
 have h1 : 2*m-1-r+1=2*m-r := by omega
 have h2 : 2*m-(2*m-1-r)=r+1 := by omega
 rw [h1,h2,min_comm]
theorem pair_score_sum (m k : ℕ) (hk : k < m) :
 score m k + score m (m+k)=m+1 := by
 unfold score
 have h1 : k+1≤2*m-k := by omega
 have h2 : 2*m-(m+k)≤ m+k+1 := by omega
 rw [min_eq_left h1,min_eq_right h2]
 omega
theorem total_score (m : ℕ) :
 ∑ r ∈ range (2*m), score m r = m*(m+1) := by
 rw [two_mul,Finset.sum_range_add,←Finset.sum_add_distrib]
 have h : (∑ r ∈ range m,(score m r+score m (m+r))) =
   ∑ r ∈ range m,(m+1) := by
   apply Finset.sum_congr rfl
   intro r hr
   exact pair_score_sum m r (Finset.mem_range.mp hr)
 rw [h,Finset.sum_const,Finset.card_range]
 simp [nsmul_eq_mul]
theorem split_complement (m : ℕ) (A B : Finset ℕ)
 (hd : Disjoint A B) (hc : A∪B=range (2*m)) :
 (∑ r ∈ A,score m r)+(∑ r ∈ B,score m r)=m*(m+1) := by
 rw [←Finset.sum_union hd,hc,total_score]
theorem nondegenerate_witness :
 (∑ r ∈ ({0,5}:Finset ℕ),score 3 r)=2 ∧
 (∑ r ∈ ({2,3}:Finset ℕ),score 3 r)=6 := by decide
#print axioms mirror
#print axioms pair_score_sum
#print axioms total_score
#print axioms split_complement
#print axioms nondegenerate_witness
end LeanMathProofs.Range1751_1800.N1766
