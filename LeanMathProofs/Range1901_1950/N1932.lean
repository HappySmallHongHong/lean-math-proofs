import Mathlib
/-! Slapal, DML15 (2025), Def3.2(1) and Proposition3.3 p49. Actual base tetrahedron integer coordinate inequalities; explicit A6 grid path from origin, hence C_n connectivity subset. No removed-face generality. -/
namespace LeanMathProofs.Range1901_1950.N1932
abbrev Pt := ℕ × ℕ × ℕ
def region (n : ℕ) (p : Pt) : Prop := p.1+p.2.1≤2*n ∧ p.2.2≤p.1
def step (n : ℕ) (p q : Pt) : Prop := region n p ∧ region n q ∧ ((q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1∧q.2.1=p.2.1+1∧q.2.2=p.2.2) ∨ (q.1=p.1∧q.2.1=p.2.1∧q.2.2=p.2.2+1))
theorem x_path (n x : ℕ) (h:x≤2*n) : Relation.ReflTransGen (step n) (0,0,0) (x,0,0) := by
 induction x with
 | zero => exact .refl
 | succ x ih => exact (ih (by omega)).tail (by unfold step region; simp; omega)
theorem xy_path (n x y : ℕ) (h:x+y≤2*n) : Relation.ReflTransGen (step n) (0,0,0) (x,y,0) := by
 induction y with
 | zero => exact x_path n x (by omega)
 | succ y ih => exact (ih (by omega)).tail (by unfold step region; simp; omega)
theorem xyz_path (n x y z : ℕ) (h:x+y≤2*n) (hz:z≤x) : Relation.ReflTransGen (step n) (0,0,0) (x,y,z) := by
 induction z with
 | zero => exact xy_path n x y h
 | succ z ih => exact (ih (by omega)).tail (by unfold step region; simp; omega)
theorem all_reach (n : ℕ) (p : Pt) (h:region n p) : Relation.ReflTransGen (step n) (0,0,0) p := by rcases p with ⟨x,y,z⟩; exact xyz_path n x y z h.1 h.2
#print axioms LeanMathProofs.Range1901_1950.N1932.x_path
#print axioms LeanMathProofs.Range1901_1950.N1932.xy_path
#print axioms LeanMathProofs.Range1901_1950.N1932.xyz_path
#print axioms LeanMathProofs.Range1901_1950.N1932.all_reach
end LeanMathProofs.Range1901_1950.N1932
