import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Esteban and Ray, On the Measurement of Polarization (1994),
https://pages.nyu.edu/debraj/Courses/Readings/Esteban%20Ray94.pdf
two-point distribution, identification parameter α=1, normalization K=1.
This models the stated representation, not the characterization theorem. -/
noncomputable section
namespace LeanMathProofs.Range1001_1050.N1002

/-- Identity-alienation framework, §3.1.2 Eq. (1), with globally continuous
extensions from the nonnegative domain. -/
structure Framework where
  ident : ℝ → ℝ
  alien : ℝ → ℝ
  antagonism : ℝ → ℝ → ℝ
  identContinuous : Continuous ident
  alienContinuous : Continuous alien
  antagonismContinuous : Continuous (fun p : ℝ × ℝ => antagonism p.1 p.2)
  identPositive : ∀ p, 0 < p → 0 < ident p
  alienNonneg : ∀ x, 0 ≤ x → 0 ≤ alien x
  alienZero : alien 0 = 0
  alienMonotone : Monotone alien
  antagonismZero : ∀ i, antagonism i 0 = 0
  antagonismStrict : ∀ i x y, 0 < i → 0 < x → x < y →
    antagonism i x < antagonism i y

def twoPolar (F : Framework) (p q d : ℝ) :=
  p*q*(F.antagonism (F.ident p) (F.alien d) +
    F.antagonism (F.ident q) (F.alien d))

theorem strictSeparation (F : Framework) (p q d e : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < F.alien d)
    (he : F.alien d < F.alien e) :
    twoPolar F p q d < twoPolar F p q e := by
  unfold twoPolar
  apply mul_lt_mul_of_pos_left _ (mul_pos hp hq)
  exact add_lt_add
    (F.antagonismStrict (F.ident p) _ _ (F.identPositive p hp) hd he)
    (F.antagonismStrict (F.ident q) _ _ (F.identPositive q hq) hd he)

def standardFramework : Framework where
  ident := id
  alien := id
  antagonism i x := i*x
  identContinuous := continuous_id
  alienContinuous := continuous_id
  antagonismContinuous := continuous_fst.mul continuous_snd
  identPositive _ hp := hp
  alienNonneg _ hx := hx
  alienZero := rfl
  alienMonotone := fun _ _ h => h
  antagonismZero := by intro i; ring
  antagonismStrict i x y hi _ h := mul_lt_mul_of_pos_left h hi

theorem frameworkNonzero : twoPolar standardFramework 1 1 3 = 6 := by
  norm_num [twoPolar,standardFramework]
#print axioms strictSeparation
#print axioms standardFramework
#print axioms frameworkNonzero

structure TwoGroup where
  p : ℝ
  p_pos : 0 < p
  p_lt : p < 1
  distance : ℝ
  distance_pos : 0 < distance

def polar (g : TwoGroup) : ℝ :=
  (g.p^2*(1-g.p)+(1-g.p)^2*g.p)*g.distance

theorem factor (g : TwoGroup) : polar g = g.p*(1-g.p)*g.distance := by
  unfold polar
  ring

theorem maxAtBalance (g : TwoGroup) :
    polar g ≤ g.distance/4 := by
  rw [factor]
  have h := mul_nonneg (sq_nonneg (g.p-1/2)) g.distance_pos.le
  nlinarith

theorem eqAtBalance (g : TwoGroup) :
    polar g = g.distance/4 ↔ g.p=1/2 := by
  rw [factor]
  constructor
  · intro h
    have eq : (g.p-1/2)^2*g.distance=0 := by nlinarith
    rcases mul_eq_zero.mp eq with h'|h'
    · nlinarith
    · exact False.elim (g.distance_pos.ne' h')
  · intro h; rw [h]; ring

def model : TwoGroup := ⟨1/2, by norm_num,by norm_num,4, by norm_num⟩
theorem modelPolar : polar model=1 := by norm_num [polar,model]
#print axioms factor
#print axioms maxAtBalance
#print axioms eqAtBalance
#print axioms model
#print axioms modelPolar
end LeanMathProofs.Range1001_1050.N1002
