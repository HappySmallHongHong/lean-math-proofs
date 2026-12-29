import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0706
abbrev Point := Fin 5 × Fin 5
def idx (p : Point) := p.1.val*5+p.2.val
def distSq (p q : Point) : ℤ :=
  ((p.1.val : ℤ)-q.1.val)^2+((p.2.val : ℤ)-q.2.val)^2
def countPairs : Finset (Point × Point) :=
  Finset.univ.filter (fun pq => idx pq.1 < idx pq.2 ∧
    ∃ k : Fin 6, distSq pq.1 pq.2 = (k.val : ℤ)^2)
theorem count : countPairs.card=108 := by decide +kernel
theorem bound (p q : Point) (k : ℕ)
    (h : distSq p q=(k : ℤ)^2) : k<6 := by
  have hp := p.1.isLt
  have hq := q.1.isLt
  have hp' := p.2.isLt
  have hq' := q.2.isLt
  unfold distSq at h
  have hh : ((p.1.val:ℤ)-q.1.val)^2≤16 := by
    have hL : -4≤(p.1.val:ℤ)-q.1.val := by omega
    have hU : (p.1.val:ℤ)-q.1.val≤4 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hL)]
  have hh' : ((p.2.val:ℤ)-q.2.val)^2≤16 := by
    have hL : -4≤(p.2.val:ℤ)-q.2.val := by omega
    have hU : (p.2.val:ℤ)-q.2.val≤4 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hL)]
  by_contra! hk
  have hk' : (6:ℤ)≤k := by omega
  nlinarith
#print axioms count
#print axioms bound
end LeanMathProofs.Range0701_0750.N0706
