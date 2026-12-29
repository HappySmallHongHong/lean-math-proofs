import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Plata-Pérez et al., An elementary characterization of the Gini index,
DOI 10.1016/j.mathsocsci.2015.01.002, §3–4. Ordered unit simplex for two
individuals, after scale independence and symmetry; standardization and
affine comonotone separability. -/
noncomputable section
namespace LeanMathProofs.Range1001_1050.N1028
structure Index where
  f : ℝ → ℝ
  equal : f (1/2)=0
  extreme : f 0=1/2
  affine : ∀ x y t, 0 ≤ x → x ≤ 1/2 → 0 ≤ y → y ≤ 1/2 →
    0 ≤ t → t ≤ 1 →
    f (t*x+(1-t)*y)=t*f x+(1-t)*f y

theorem unique (I : Index) (x : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1/2) :
    I.f x=1/2-x := by
  have h := I.affine (1/2) 0 (2*x) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [I.equal,I.extreme] at h
  have he : 2*x*(1/2)+(1-2*x)*0=x := by ring
  rw [he] at h
  linarith

def model : Index where
  f x := 1/2-x
  equal := by norm_num
  extreme := by norm_num
  affine := by intros; ring

theorem unequalExample : model.f (1/4)=1/4 := by norm_num [model]
#print axioms unique
#print axioms model
#print axioms unequalExample
end LeanMathProofs.Range1001_1050.N1028
