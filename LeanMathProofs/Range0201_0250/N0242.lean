import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# Euclid 2018 Q7(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html
Normalize W=(0,0), Y=(d,2d), d≠0, since diagonal WY has slope 2.
Let X=(x,y). Adjacent side vectors WX=(x,y), XY=(d-x,2d-y)
are perpendicular and equally long. Both orientations of the square
are represented. Prove both side slopes exist and their sum is −8/3.
-/
namespace LeanMathProofs.Range0201_0250.N0242
theorem slopes_sum (d x y : ℝ) (hd : d≠0)
    (heq : x^2+y^2=(d-x)^2+(2*d-y)^2)
    (hperp : x*(d-x)+y*(2*d-y)=0) :
    x≠0 ∧ d-x≠0 ∧ y/x+(2*d-y)/(d-x)= -(8/3) := by
  have hf : d*(2*x+4*y-5*d)=0 := by nlinarith only [heq]
  have hl : 2*x+4*y=5*d := by
    linarith [(mul_eq_zero.mp hf).resolve_left hd]
  have hx : x=(5*d-4*y)/2 := by linarith
  rw [hx] at hperp
  have hfactor : (2*y-d)*(2*y-3*d)=0 := by nlinarith only [hperp]
  rcases mul_eq_zero.mp hfactor with h | h
  · have hy : y=d/2 := by linarith
    have hx' : x=3*d/2 := by linarith
    have hn1 : x≠0 := by intro he; rw [hx'] at he; exact hd (by linarith)
    have hn2 : d-x≠0 := by intro he; rw [hx'] at he; exact hd (by linarith)
    refine ⟨hn1,hn2,?_⟩
    rw [hx',hy]
    rw [show d-3*d/2= -d/2 by ring,show 2*d-d/2=3*d/2 by ring]
    field_simp [hd]
    ring
  · have hy : y=3*d/2 := by linarith
    have hx' : x= -d/2 := by linarith
    have hn1 : x≠0 := by intro he; rw [hx'] at he; exact hd (by linarith)
    have hn2 : d-x≠0 := by intro he; rw [hx'] at he; exact hd (by linarith)
    refine ⟨hn1,hn2,?_⟩
    rw [hx',hy]
    rw [show d-(-d/2)=3*d/2 by ring,show 2*d-3*d/2=d/2 by ring]
    field_simp [hd]
    ring
#print axioms slopes_sum
end LeanMathProofs.Range0201_0250.N0242
