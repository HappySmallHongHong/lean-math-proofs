import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Unary, two-element-base reduct of the four arity-preserving DFS
postulates Z1, Z2, Z3 and Z5 (not the full multi-arity DFS).
Glöckner, Fuzzy Quantifiers: A Natural Language Technique for Data Fusion:
https://archive.air.cit.tum.de/2018/Main/Publications/Gloeckner2001a.pdf#page=2
Bernoulli expectation is a concrete mechanism on all four crisp subsets.
-/
namespace LeanMathProofs.Range0601_0650.N0620
abbrev Q := Bool → Bool → ℝ
def grade (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1
def valid (q : Q) := ∀ a b, grade (q a b)
def crisp (a : Bool) : ℝ := if a then 1 else 0
def dual (q : Q) : Q := fun a b => 1-q (!a) (!b)
def anti (q : Q) : Prop :=
  (∀ b, q true b ≤ q false b) ∧ ∀ a, q a true ≤ q a false
structure QFM where
  f : Q → ℝ → ℝ → ℝ
  range : ∀ q x y, valid q → grade x → grade y → grade (f q x y)
  general : ∀ q a b, valid q → f q (crisp a) (crisp b) = q a b
  proj1 : ∀ x y, grade x → grade y → f (fun a _ => crisp a) x y = x
  proj2 : ∀ x y, grade x → grade y → f (fun _ b => crisp b) x y = y
  duality : ∀ q x y, valid q → grade x → grade y →
    f (dual q) x y = 1-f q (1-x) (1-y)
  antitone : ∀ q, valid q → anti q →
    ∀ x x' y y', grade x → grade x' → grade y → grade y' →
    x ≤ x' → y ≤ y' → f q x' y' ≤ f q x y

def blend (q : Q) (x y : ℝ) :=
  (1-x)*((1-y)*q false false + y*q false true) +
  x*((1-y)*q true false + y*q true true)

theorem gradeBlend {a b t : ℝ} (ha : grade a) (hb : grade b) (ht : grade t) :
    grade ((1-t)*a+t*b) := by
  rcases ha with ⟨ha0,ha1⟩; rcases hb with ⟨hb0,hb1⟩; rcases ht with ⟨ht0,ht1⟩
  refine ⟨add_nonneg (mul_nonneg (by linarith) ha0) (mul_nonneg ht0 hb0), ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ 1-t by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hb1 ht0
  linarith

theorem blendAntiY (q : Q) (h : anti q) {x y y' : ℝ}
    (hx : grade x) (hy : y ≤ y') : blend q x y' ≤ blend q x y := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (h.2 false))
  have h₂ := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (h.2 true))
  have h₃ : (1-y')*q false false + y'*q false true ≤ (1-y)*q false false+y*q false true := by nlinarith
  have h₄ : (1-y')*q true false + y'*q true true ≤ (1-y)*q true false+y*q true true := by nlinarith
  unfold blend
  exact add_le_add (mul_le_mul_of_nonneg_left h₃ (by linarith [hx.2])) (mul_le_mul_of_nonneg_left h₄ hx.1)

theorem blendAntiX (q : Q) (h : anti q) {x x' y : ℝ}
    (hy : grade y) (hx : x ≤ x') : blend q x' y ≤ blend q x y := by
  have h₁ := mul_le_mul_of_nonneg_left (h.1 false) (show 0 ≤ 1-y by linarith [hy.2])
  have h₂ := mul_le_mul_of_nonneg_left (h.1 true) hy.1
  have h₃ := add_le_add h₁ h₂
  have h₄ := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h₃)
  unfold blend
  nlinarith

noncomputable def model : QFM where
  f := blend
  range q x y hq hx hy := gradeBlend (gradeBlend (hq false false) (hq false true) hy)
    (gradeBlend (hq true false) (hq true true) hy) hx
  general := by intro q a b _; cases a <;> cases b <;> simp [blend,crisp]
  proj1 := by intro x y _ _; simp [blend, crisp]
  proj2 := by intro x y _ _; simp [blend,crisp]; ring
  duality := by intro q x y _ _ _; simp [blend,dual]; ring
  antitone := by
    intro q _ h x x' y y' hx hx' hy hy' hxx hyy
    exact (blendAntiX q h hy' hxx).trans (blendAntiY q h hx hyy)

theorem projectionDual (F : QFM) (x y : ℝ) (hx : grade x) (hy : grade y) :
    F.f (dual (fun a _ => crisp a)) x y = x := by
  have h : dual (fun a _ => crisp a) = (fun a _ => crisp a) := by
    funext a b
    cases a <;> simp [dual,crisp]
  rw [h]
  exact F.proj1 x y hx hy
#print axioms blendAntiY
#print axioms blendAntiX
#print axioms model
#print axioms projectionDual
end LeanMathProofs.Range0601_0650.N0620
