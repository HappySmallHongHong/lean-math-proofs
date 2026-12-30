import Mathlib

/- KuiperCyclicOffsets — Astropy funcs.py kuiper lines1480-1487
Three-point Kuiper statistic from ordered CDF coordinates; offset range and cyclic cut invariance; valid-domain cut and nonuniform witness.
https://raw.githubusercontent.com/astropy/astropy/main/astropy/stats/funcs.py -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1808
def spread (a b c : ℝ) : ℝ := max a (max b c)-min a (min b c)
def statistic (a b c : ℝ) : ℝ :=
 max a (max (b-1/3) (c-2/3)) + max (1/3-a) (max (2/3-b) (1-c))
theorem spread_shift (a b c t : ℝ) : spread (a+t) (b+t) (c+t) = spread a b c := by
 unfold spread
 simp only [max_add_add_right,min_add_add_right]
 ring
theorem spread_rotate (a b c : ℝ) : spread b c a = spread a b c := by
 unfold spread; simp only [max_comm,max_left_comm,max_assoc,min_comm,min_left_comm,min_assoc]
theorem offset_form (a b c : ℝ) : statistic a b c = 1/3+spread a (b-1/3) (c-2/3) := by
 unfold statistic spread
 have h1 : 2/3-b = (1/3:ℝ)-(b-1/3) := by ring
 have h2 : 1-c = (1/3:ℝ)-(c-2/3) := by ring
 rw [h1,h2]
 have hm (x y t : ℝ) : max (t-x) (t-y)=t-min x y := by
   rcases le_total x y with h|h
   · rw [min_eq_left h,max_eq_left (by linarith)]
   · rw [min_eq_right h,max_eq_right (by linarith)]
 rw [hm,hm]; ring
theorem cyclic_cut (a b c t : ℝ) :
 statistic (b-t) (c-t) (a+1-t) = statistic a b c := by
 rw [offset_form,offset_form]
 have h : spread (b-t) (c-t-1/3) (a+1-t-2/3) =
   spread ((b-1/3)+(1/3-t)) ((c-2/3)+(1/3-t)) (a+(1/3-t)) := by
   congr 1 <;> ring
 rw [h,spread_shift,spread_rotate]
theorem sample_witness : statistic (1/10) (1/5) (7/10) = statistic (1/20) (11/20) (19/20) := by
 have h := cyclic_cut (1/10) (1/5) (7/10) (3/20)
 norm_num at h
 exact h.symm
theorem valid_cut (a b c t : ℝ) (ha : 0≤a) (hat : a≤t) (htb : t≤b) (hbc : b≤c) (hc : c≤1) :
 0≤b-t ∧ b-t≤c-t ∧ c-t≤a+1-t ∧ a+1-t≤1 ∧ statistic (b-t) (c-t) (a+1-t)=statistic a b c := by
 exact ⟨by linarith,by linarith,by linarith,by linarith,cyclic_cut a b c t⟩
#print axioms spread_shift
#print axioms spread_rotate
#print axioms offset_form
#print axioms cyclic_cut
#print axioms sample_witness

#print axioms valid_cut
end LeanMathProofs.Range1801_1850.N1808
