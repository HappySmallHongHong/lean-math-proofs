import Mathlib

/- BaselgaNestednessResidual — CRAN betapart source beta.pair sorensen lines30-50
Finite incidence sets and three-count Sørensen/Simpson/Baselga nestedness decomposition; sharp strict residual criterion and concrete finite sites.
https://raw.githubusercontent.com/cran/betapart/master/R/betapart.R -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1868
def sor (a b c : ℝ) := (b+c)/(2*a+b+c)
def sim (a b c : ℝ) := min b c/(a+min b c)
def sne (a b c : ℝ) := a*|b-c|/((a+min b c)*(2*a+b+c))
theorem decomposition (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
 (hd : 0 < a+min b c) : sor a b c = sim a b c+sne a b c := by
 rcases le_total b c with h|h
 · have h2 : 0 < 2*a+b+c := by rw [min_eq_left h] at hd; linarith
   simp only [sor,sim,sne,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
   rw [min_eq_left h] at hd
   field_simp [ne_of_gt hd,ne_of_gt h2]; ring
 · have h2 : 0 < 2*a+b+c := by rw [min_eq_right h] at hd; linarith
   simp only [sor,sim,sne,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
   rw [min_eq_right h] at hd
   field_simp [ne_of_gt hd,ne_of_gt h2]; ring
theorem strict_residual (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
 (hd : 0 < a+min b c) : 0 < sne a b c ↔ 0 < a ∧ b ≠ c := by
 have h2 : 0 < 2*a+b+c := by
   rcases le_total b c with h|h
   · rw [min_eq_left h] at hd; linarith
   · rw [min_eq_right h] at hd; linarith
 unfold sne
 rw [div_pos_iff_of_pos_right (mul_pos hd h2)]
 constructor
 · intro h
   have hab := abs_nonneg (b-c)
   constructor
   · by_contra hn
     have hz : a=0 := le_antisymm (le_of_not_gt hn) ha
     simp [hz] at h
   · intro he
     simp [he] at h
 · rintro ⟨h,hn⟩
   exact mul_pos h (abs_pos.mpr (sub_ne_zero.mpr hn))
def counts (A B : Finset ℕ) : ℝ × ℝ × ℝ :=
 ((A ∩ B).card, (A \ B).card, (B \ A).card)
theorem actual_sites : counts {0,1,2} {1,2,3,4}=(2,1,2) ∧
 counts {0,1} {0,1,2}=(2,0,1) ∧ sim 2 0 1=0 ∧ sne 2 0 1=1/5 ∧ sne 1 2 2=0 := by
 have ha : (({0,1,2}:Finset ℕ) ∩ {1,2,3,4}).card=2 := by decide
 have hb : (({0,1,2}:Finset ℕ) \ {1,2,3,4}).card=1 := by decide
 have hc : (({1,2,3,4}:Finset ℕ) \ {0,1,2}).card=2 := by decide
 have hd : (({0,1}:Finset ℕ) ∩ {0,1,2}).card=2 := by decide
 have he : (({0,1}:Finset ℕ) \ {0,1,2}).card=0 := by decide
 have hf : (({0,1,2}:Finset ℕ) \ {0,1}).card=1 := by decide
 rw [show counts {0,1,2} {1,2,3,4}=(2,1,2) by unfold counts; rw [ha,hb,hc]; norm_num,show counts {0,1} {0,1,2}=(2,0,1) by unfold counts; rw [hd,he,hf]; norm_num]
 norm_num [sim,sne,min_def]
#print axioms decomposition
#print axioms strict_residual
#print axioms actual_sites
end LeanMathProofs.Range1851_1900.N1868
