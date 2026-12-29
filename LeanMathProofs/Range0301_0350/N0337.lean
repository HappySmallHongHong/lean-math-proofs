import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# CIMC 2021 B2(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021CIMC.html
The radius-25 and radius-16 circles touch the same horizontal line
and externally touch each other. Normalize centers P=(0,25), Q=(d,16),
d>0; P,Q distance is 41, so d²+9²=41². The smaller circle shown between
their line tangency points has center M=(u,r), 0<u<d, r>0; touching
each gives squared distance equations x²+(25-r)²=(25+r)² and
(d-x)²+(16-r)²=(16+r)². All circles lie above that line.
-/
namespace LeanMathProofs.Range0301_0350.N0337
def Config (d u r : ℝ) : Prop :=
  0<d ∧ 0<u ∧ u<d ∧ 0<r ∧ d^2+9^2=41^2 ∧
  u^2+(25-r)^2=(25+r)^2 ∧ (d-u)^2+(16-r)^2=(16+r)^2
theorem radius (d u r : ℝ) (h : Config d u r) : r=400/81 := by
  rcases h with ⟨hd,hu,hu',hr,hdiam,hp,hq⟩
  have hf : (d-40)*(d+40)=0 := by nlinarith only [hdiam]
  have hd' : d=40 := by rcases mul_eq_zero.mp hf with h | h <;> linarith
  have hs : u^2=100*r := by nlinarith only [hp]
  have ht : (d-u)^2=64*r := by nlinarith only [hq]
  have hf' : (4*u-5*(d-u))*(4*u+5*(d-u))=0 := by nlinarith only [hs,ht]
  have hlin : 4*u=5*(d-u) := by
    rcases mul_eq_zero.mp hf' with h | h <;> linarith
  have hu'' : u=200/9 := by linarith
  rw [hu''] at hs
  linarith
theorem attainable : Config 40 (200/9) (400/81) := by norm_num [Config]
#print axioms radius
#print axioms attainable
end LeanMathProofs.Range0301_0350.N0337
