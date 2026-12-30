import Mathlib

/- HDBSCANCondensedStability — hdbscan _hdbscan_tree.pyx compute_stability lines203–255, HDBSCAN guide bottom-up selection
Source-defined condensed-tree stability row accounting for one nonroot parent with two children and positive sizes; exact threshold and explicit parent/sibling/leaf event bookkeeping, not real clustering.
https://raw.githubusercontent.com/scikit-learn-contrib/hdbscan/master/hdbscan/_hdbscan_tree.pyx -/
set_option autoImplicit false
namespace LeanMathProofs.Range1851_1900.N1875
structure Edge where
 born : ℚ
 exit : ℚ
 size : ℕ
def stability (es : List Edge) : ℚ := (es.map fun e=>(e.exit-e.born)*(e.size:ℚ)).sum
def parent (m n : ℕ) (b s : ℚ) : List Edge := [⟨b,s,m⟩,⟨b,s,n⟩]
def leaves (m n : ℕ) (s u v : ℚ) : List Edge :=
 List.replicate m ⟨s,u,1⟩ ++ List.replicate n ⟨s,v,1⟩
theorem parent_score (m n : ℕ) (b s : ℚ) : stability (parent m n b s)=(m+n:ℚ)*(s-b) := by
 simp [stability,parent]; ring
theorem leaves_score (m n : ℕ) (s u v : ℚ) : stability (leaves m n s u v)=(m:ℚ)*(u-s)+(n:ℚ)*(v-s) := by
 simp [leaves,stability,List.map_replicate,List.sum_replicate]
theorem children_threshold (m n : ℕ) (b s u v : ℚ) :
 stability (parent m n b s) < stability (leaves m n s u v) ↔
 (m:ℚ)*u+(n:ℚ)*v+(m+n:ℚ)*b > 2*(m+n:ℚ)*s := by
 rw [parent_score,leaves_score]; constructor <;> intro h <;> linarith
theorem concrete_tree : stability (parent 2 3 1 2)=5 ∧ stability (leaves 2 3 2 3 4)=8 ∧
 stability (leaves 2 3 2 (5/2) (5/2)) < stability (parent 2 3 1 2) := by
 norm_num [parent_score,leaves_score]
def rootRows : List Edge := [⟨0,1,5⟩,⟨0,1,2⟩]
def siblingRows : List Edge := List.replicate 2 ⟨1,3,1⟩
theorem concrete_nonroot_bookkeeping :
 stability rootRows=7 ∧ stability siblingRows=4 ∧
 (rootRows.map Edge.size).sum=7 ∧ ((parent 2 3 1 2).map Edge.size).sum=5 ∧
 ((leaves 2 3 2 3 4).map Edge.size).sum=5 ∧
 (rootRows.map Edge.exit).headD 0=1 := by
 norm_num [rootRows,siblingRows,stability,parent,leaves]
#print axioms concrete_nonroot_bookkeeping
#print axioms parent_score
#print axioms leaves_score
#print axioms children_threshold
#print axioms concrete_tree
end LeanMathProofs.Range1851_1900.N1875
