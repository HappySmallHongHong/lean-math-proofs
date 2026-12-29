import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2023 Q6(b): square in a lattice
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023EuclidContest.html
Take the top-left grid point as (0,0), with x rightward and y downward.
The four named line segments have supporting lines y=x/3,
y=x/3+1, y=-3x+3, y=-3x+6. Their intersections A,B,C,D are encoded.
Since ABCD is the stated square, its area is squared length AB, which
we compute, and also compute the adjacent-side determinant.
-/
namespace LeanMathProofs.Range0051_0100.N0054
def Config (ax ay bx bY cx cy dx dy : ℝ) : Prop :=
  ay=ax/3 ∧ ay=6-3*ax ∧ bY=bx/3+1 ∧ bY=6-3*bx ∧
  cy=cx/3+1 ∧ cy=3-3*cx ∧ dy=dx/3 ∧ dy=3-3*dx
theorem lattice_area (ax ay bx bY cx cy dx dy : ℝ) (h : Config ax ay bx bY cx cy dx dy) :
    (bx-ax)^2+(bY-ay)^2=9/10 ∧
    |(bx-ax)*(dy-ay)-(bY-ay)*(dx-ax)|=9/10 := by
  rcases h with ⟨h1,h2,h3,h4,_,_,h7,h8⟩
  have hax : ax=9/5 := by linarith
  have hay : ay=3/5 := by linarith
  have hbx : bx=3/2 := by linarith
  have hby : bY=3/2 := by linarith
  have hdx : dx=9/10 := by linarith
  have hdy : dy=3/10 := by linarith
  rw [hax,hay,hbx,hby,hdx,hdy]
  norm_num
theorem config_exists : ∃ ax ay bx bY cx cy dx dy : ℝ,
    Config ax ay bx bY cx cy dx dy := by
  refine ⟨9/5,3/5,3/2,3/2,3/5,6/5,9/10,3/10,?_⟩
  norm_num [Config]
#print axioms lattice_area
#print axioms config_exists
end LeanMathProofs.Range0051_0100.N0054
