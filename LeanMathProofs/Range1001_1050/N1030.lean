import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Smets, Constructing the Pignistic Probability Function in a Context
of Uncertainty, https://iridia.ulb.ac.be/~psmets/Pignistic_Transformation.pdf.
Two-element closed-world frame, mass of the singletons a,b and whole frame c.
Linearity on mixtures plus normalized categorical masses. -/
noncomputable section
namespace LeanMathProofs.Range1001_1050.N1030

structure Transform where
  p : ℝ → ℝ → ℝ → ℝ
  catA : p 1 0 0=1
  catB : p 0 1 0=0
  vacuous : p 0 0 1=1/2
  affine : ∀ a b c x y z t,
    0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=1 →
    0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=1 →
    0 ≤ t → t ≤ 1 →
    p (t*a+(1-t)*x) (t*b+(1-t)*y) (t*c+(1-t)*z)
      = t*p a b c+(1-t)*p x y z

theorem representation (T : Transform) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b+c=1) : T.p a b c=a+c/2 := by
  by_cases h1 : a=1
  · have hb0 : b=0 := by linarith
    have hc0 : c=0 := by linarith
    rw [h1,hb0,hc0,T.catA]
    norm_num
  have ale : a ≤ 1 := by linarith
  have alt : a < 1 := lt_of_le_of_ne ale h1
  have ap : 0 < 1-a := by linarith
  have n : b/(1-a)+c/(1-a)=1 := by field_simp [ap.ne']; linarith
  have hh : T.p 0 (b/(1-a)) (c/(1-a))=c/(1-a)/2 := by
    have m := T.affine 0 1 0 0 0 1 (b/(1-a)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (div_nonneg hb ap.le) (by
        have := div_nonneg hc ap.le
        linarith)
    rw [T.catB,T.vacuous] at m
    simp at m
    have e : 1-b/(1-a)=c/(1-a) := by linarith
    rw [e] at m
    linarith
  have m := T.affine 1 0 0 0 (b/(1-a)) (c/(1-a)) a
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (div_nonneg hb ap.le) (div_nonneg hc ap.le)
    (by linarith) ha (by linarith)
  rw [T.catA,hh] at m
  have eb : (1-a)*(b/(1-a))=b := by field_simp [ap.ne']
  have ec : (1-a)*(c/(1-a))=c := by field_simp [ap.ne']
  have ec' : (1-a)*(c/(1-a)/2)=c/2 := by rw [← mul_div_assoc,ec]
  simpa [eb,ec,ec'] using m

def model : Transform where
  p a _ c := a+c/2
  catA := by norm_num
  catB := by norm_num
  vacuous := by norm_num
  affine := by intros; ring

theorem modelExample : model.p (1/4) (1/4) (1/2)=1/2 := by norm_num [model]
#print axioms representation
#print axioms model
#print axioms modelExample
end LeanMathProofs.Range1001_1050.N1030
