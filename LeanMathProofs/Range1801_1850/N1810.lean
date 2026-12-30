import Mathlib

/- DaviesBouldinOuterCluster — scikit-learn Davies-Bouldin math formulation
Three two-point line clusters with positive spreads and ordered centers: strict DB decrease when only the rightmost center moves out; actual pair centroid/radius witness.
https://scikit-learn.org/stable/modules/clustering.html -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1810
def pair (s t dist : ℝ) := (s+t)/dist
def db (s t u x y z : ℝ) :=
 (max (pair s t (y-x)) (pair s u (z-x)) +
 max (pair s t (y-x)) (pair t u (z-y)) +
 max (pair s u (z-x)) (pair t u (z-y)))/3
theorem pair_shrinks (s t d e : ℝ) (hs : 0<s) (ht : 0<t) (hd : 0<d) (hde : d<e) :
 pair s t e < pair s t d := by
 unfold pair; apply (div_lt_div_iff₀ (lt_trans hd hde) hd).2
 exact mul_lt_mul_of_pos_left hde (add_pos hs ht)
theorem outer_move (s t u x y z z' : ℝ) (hs : 0<s) (ht : 0<t) (hu : 0<u)
 (hxy : x<y) (hyz : y<z) (hzz : z<z') : db s t u x y z' < db s t u x y z := by
 have h1 := pair_shrinks s u (z-x) (z'-x) hs hu (by linarith) (by linarith)
 have h2 := pair_shrinks t u (z-y) (z'-y) ht hu (by linarith) (by linarith)
 have h3 := max_le_max (le_refl (pair s t (y-x))) h1.le
 have h4 := max_le_max (le_refl (pair s t (y-x))) h2.le
 have h5 : max (pair s u (z'-x)) (pair t u (z'-y)) <
   max (pair s u (z-x)) (pair t u (z-y)) := by
   rw [max_lt_iff]; exact ⟨lt_of_lt_of_le h1 (le_max_left ..),lt_of_lt_of_le h2 (le_max_right ..)⟩
 unfold db; linarith
theorem actual_two_point_clusters (c s : ℝ) (hs : 0<s) :
 ((c-s)+(c+s))/2=c ∧ (|c-s-c|+|c+s-c|)/2=s := by
 constructor
 · ring
 · rw [show c-s-c = -s by ring,show c+s-c=s by ring,abs_neg,abs_of_pos hs]; ring
theorem witness : db 1 1 1 0 3 8 < db 1 1 1 0 3 6 :=
 outer_move 1 1 1 0 3 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms pair_shrinks
#print axioms outer_move
#print axioms actual_two_point_clusters
#print axioms witness
end LeanMathProofs.Range1801_1850.N1810
