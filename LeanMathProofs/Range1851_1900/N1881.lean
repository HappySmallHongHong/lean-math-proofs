import Mathlib

/- KirillovPanopticUniqueMatch — Kirillov et al arXiv1801.00868 §4.1 theorem1, §4.2 Eq1
Purely abstract finite disjoint segments: strict >1/2 IoU matching uniqueness in both directions, sharp threshold and PQ factorization/extra unmatched penalty. No real surveillance, targeting, image recognition or operational claims.
https://arxiv.org/pdf/1801.00868 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1881
-- Abstract finite subsets only, not real image recognition.
def iou (A B : Finset ℕ) : ℝ := ((A∩B).card:ℝ)/(A∪B).card
theorem half_implies_inter (A B : Finset ℕ) (h : 1/2 < iou A B) :
 A.card < 2*(A∩B).card := by
 have hu : 0 < (A∪B).card := by
   by_contra hn
   have hz : (A∪B).card=0 := by omega
   simp [iou,hz] at h
   linarith
 have hu' : 0 < ((A∪B).card:ℝ) := by exact_mod_cast hu
 unfold iou at h
 rw [lt_div_iff₀ hu'] at h
 have ha : A.card ≤ (A∪B).card := Finset.card_le_card Finset.subset_union_left
 have hr : (A.card:ℝ) ≤ (A∪B).card := by exact_mod_cast ha
 have ht : (A.card:ℝ) < 2*((A∩B).card:ℝ) := by linarith
 exact_mod_cast ht
theorem unique_match (P A B : Finset ℕ) (hd : Disjoint A B) (hA : 1/2 < iou P A) (hB : 1/2 < iou P B) : False := by
 have a:=half_implies_inter P A hA; have b:=half_implies_inter P B hB
 have hh : Disjoint (P∩A) (P∩B) := hd.mono Finset.inter_subset_right Finset.inter_subset_right
 have hs : (P∩A)∪(P∩B)⊆P := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
 have hc:=Finset.card_le_card hs
 rw [Finset.card_union_of_disjoint hh] at hc
 omega
theorem half_is_sharp : Disjoint ({0}:Finset ℕ) {1} ∧ iou {0,1} {0}=1/2 ∧ iou {0,1} {1}=1/2 := by
 constructor
 · decide
 · norm_num [iou]
def pq (s p f n : ℝ) := s/(p+(f+n)/2)
theorem factorization (s p f n : ℝ) (hp : 0 < p) (hf : 0 ≤ f) (hn : 0 ≤ n) :
 pq s p f n=(s/p)*(p/(p+(f+n)/2)) := by
 have hd : p+(f+n)/2 ≠ 0 := ne_of_gt (by positivity)
 unfold pq; field_simp [ne_of_gt hp,hd]; ring
theorem actual_unmatched : pq 1 1 0 0=1 ∧ pq 1 1 1 0=2/3 := by norm_num [pq]
theorem symmetric (A B : Finset ℕ) : iou A B=iou B A := by simp [iou,Finset.inter_comm,Finset.union_comm]
theorem unique_match_reverse (P Q A : Finset ℕ) (hd : Disjoint P Q) (hP : 1/2 < iou P A) (hQ : 1/2 < iou Q A) : False := by
 exact unique_match A P Q hd (by simpa only [symmetric A P] using hP) (by simpa only [symmetric A Q] using hQ)
#print axioms symmetric
#print axioms unique_match_reverse
#print axioms half_implies_inter
#print axioms unique_match
#print axioms half_is_sharp
#print axioms factorization
#print axioms actual_unmatched
end LeanMathProofs.Range1851_1900.N1881
