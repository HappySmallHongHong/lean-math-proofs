import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Birnbaum and Saunders (1969), A New Family of Life Distributions,
DOI10.2307/3212003. Positive shape alpha, scale beta. The standardized
fatigue-life transformation is written in square-root coordinates
r = sqrt(t/beta), and the inverse equation is verified algebraically. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1107
structure Model where
  shape : ℝ
  scale : ℝ
  shapePos : 0<shape
  scalePos : 0<scale
def z (M : Model) (r : ℝ) := (r-1/r)/M.shape
def time (M : Model) (r : ℝ) := M.scale*r^2
theorem reciprocalStandard (M : Model) (r : ℝ) (hr:0<r) :
    z M (1/r)= -z M r := by
  unfold z
  field_simp [hr.ne',M.shapePos.ne']
theorem reciprocalTime (M : Model) (r : ℝ) (hr:0<r) :
    time M r*time M (1/r)=M.scale^2 := by
  unfold time
  field_simp [hr.ne']
  all_goals ring
theorem strictlyIncreasing (M : Model) (r s : ℝ) (hr:0<r) (h:r<s) : z M r<z M s := by
  have hi: 1/s<1/r := div_lt_div_of_pos_left (by norm_num) hr h
  unfold z
  exact div_lt_div_of_pos_right (by linarith) M.shapePos
theorem inverseEquation (M : Model) (r q : ℝ) (hr:0<r) :
    z M r=q ↔ r^2-M.shape*q*r-1=0 := by
  unfold z
  rw [div_eq_iff M.shapePos.ne']
  constructor
  · intro h
    have h' : r*(r-1/r)=r*(q*M.shape) := congrArg (fun x : ℝ => r*x) h
    field_simp [hr.ne'] at h'
    nlinarith
  · intro h
    apply (mul_left_cancel₀ hr.ne')
    field_simp [hr.ne']
    nlinarith
theorem medianCoordinate (M : Model) : z M 1=0 ∧ time M 1=M.scale := by simp [z,time]
def model : Model := ⟨1,2,by norm_num,by norm_num⟩
theorem concrete : time model 2=8 ∧ time model (1/2)=1/2 ∧ z model 2=3/2 := by
  norm_num [time,z,model]
#print axioms reciprocalStandard
#print axioms reciprocalTime
#print axioms strictlyIncreasing
#print axioms inverseEquation
#print axioms medianCoordinate
#print axioms concrete
end LeanMathProofs.Range1101_1150.N1107
