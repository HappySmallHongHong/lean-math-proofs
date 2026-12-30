import Mathlib

/- XieBeniMembership — Maulik/Bandyopadhyay 2002 comparative primary p2 Eq6
Two-center two-point fuzzy Xie-Beni membership objective with actual squared distances and normalized separation; exact unique minimizer, interior memberships, explicit better-score witness.
https://cs.nju.edu.cn/zhouzh/zhouzh.files/course/dm/reading/reading06/maulik_tpami02.pdf -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1826
def objective (a b u : ℝ) := a*u^2+b*(1-u)^2
def opt (a b : ℝ) := b/(a+b)
def xb (c d x y u v : ℝ) :=
 (objective ((x-c)^2) ((x-d)^2) u+objective ((y-c)^2) ((y-d)^2) v)/(2*(d-c)^2)
theorem gap (a b u : ℝ) (ha : 0<a) (hb : 0<b) :
 objective a b u-objective a b (opt a b)=(a+b)*(u-opt a b)^2 := by
 have h : a+b≠0 := ne_of_gt (add_pos ha hb)
 unfold objective opt; field_simp; ring
theorem inside (a b : ℝ) (ha : 0<a) (hb : 0<b) : 0<opt a b ∧ opt a b<1 := by
 unfold opt; exact ⟨div_pos hb (add_pos ha hb),(div_lt_iff₀ (add_pos ha hb)).2 (by linarith)⟩
theorem unique_pair (c d x y u v : ℝ) (hc : c<x) (hx : x<d) (hy : c<y) (hyd : y<d) :
 let a:=(x-c)^2; let b:=(x-d)^2; let e:=(y-c)^2; let f:=(y-d)^2
 xb c d x y (opt a b) (opt e f)≤xb c d x y u v ∧
 (xb c d x y (opt a b) (opt e f)=xb c d x y u v ↔ u=opt a b ∧ v=opt e f) := by
 dsimp
 have ha : 0<(x-c)^2 := sq_pos_of_pos (sub_pos.mpr hc)
 have hb : 0<(x-d)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hx))
 have he : 0<(y-c)^2 := sq_pos_of_pos (sub_pos.mpr hy)
 have hf : 0<(y-d)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hyd))
 have hden : 0<2*(d-c)^2 := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr (lt_trans hc hx)))
 have h1 := gap ((x-c)^2) ((x-d)^2) u ha hb
 have h2 := gap ((y-c)^2) ((y-d)^2) v he hf
 have hn1 : 0<((x-c)^2+(x-d)^2) := add_pos ha hb
 have hn2 : 0<((y-c)^2+(y-d)^2) := add_pos he hf
 have hg1 := mul_nonneg hn1.le (sq_nonneg (u-opt ((x-c)^2) ((x-d)^2)))
 have hg2 := mul_nonneg hn2.le (sq_nonneg (v-opt ((y-c)^2) ((y-d)^2)))
 unfold xb
 constructor
 · apply (div_le_div_iff_of_pos_right hden).2; linarith
 · rw [div_left_inj' (ne_of_gt hden)]
   constructor
   · intro h
     have hz1 : ((x-c)^2+(x-d)^2)*(u-opt ((x-c)^2) ((x-d)^2))^2=0 := by linarith
     have hz2 : ((y-c)^2+(y-d)^2)*(v-opt ((y-c)^2) ((y-d)^2))^2=0 := by linarith
     exact ⟨sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz1).resolve_left (ne_of_gt hn1))),
       sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz2).resolve_left (ne_of_gt hn2)))⟩
   · rintro ⟨rfl,rfl⟩; rfl
theorem witness : opt (((1:ℝ)-0)^2) (((1:ℝ)-3)^2) = 4/5 := by norm_num [opt]
theorem two_point_witness :
 xb 0 3 1 2 (4/5) (1/5) = 4/45 ∧
 xb 0 3 1 2 (4/5) (1/5) < xb 0 3 1 2 (1/2) (1/2) := by
 norm_num [xb,objective]
#print axioms gap
#print axioms inside
#print axioms unique_pair
#print axioms witness

#print axioms two_point_witness
end LeanMathProofs.Range1801_1850.N1826
