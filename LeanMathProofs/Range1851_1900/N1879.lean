import Mathlib

/- BergmannPerRegionOverlap — Bergmann et al IJCV2021 §4.2 Eq9 threshold-level PRO
Two disjoint abstract finite regions, equal-region PRO and pooled pixel recall ranking reversal; concrete finite sets and exact thresholds, no AUC or operational claims.
https://link.springer.com/content/pdf/10.1007/s11263-020-01400-4.pdf -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1879
def pro (m n x y : ℝ) := (x/m+y/n)/2
def micro (m n x y : ℝ) := (x+y)/(m+n)
theorem reversal (m n k : ℝ) (hm : 0 < m) (hmk : m < k) (hkn : k < n) :
 pro m n m 0 > pro m n 0 k ∧ micro m n m 0 < micro m n 0 k := by
 have hn : 0 < n := by linarith
 unfold pro micro
 rw [div_self (ne_of_gt hm),zero_div,zero_div,add_zero,zero_add,add_zero,zero_add]
 constructor
 · apply div_lt_div_of_pos_right _ (by norm_num)
   exact (div_lt_one hn).mpr hkn
 · exact div_lt_div_of_pos_right hmk (by positivity)
def region1 : Finset ℕ := {0}
def region2 : Finset ℕ := {2,3,4,5}
def predA : Finset ℕ := {0}
def predB : Finset ℕ := {2,3,4}
def measured (P : Finset ℕ) : ℝ × ℝ :=
 (pro region1.card region2.card (P∩region1).card (P∩region2).card,
 micro region1.card region2.card (P∩region1).card (P∩region2).card)
theorem actual_regions : Disjoint region1 region2 ∧ measured predA=(1/2,1/5) ∧ measured predB=(3/8,3/5) := by
 constructor
 · decide
 · norm_num [measured,region1,region2,predA,predB,pro,micro]
#print axioms reversal
#print axioms actual_regions
end LeanMathProofs.Range1851_1900.N1879
