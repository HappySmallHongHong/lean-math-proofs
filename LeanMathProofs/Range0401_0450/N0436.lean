import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Rätz orthogonality axioms O1–O4, real plane scope,
https://www.math.ubbcluj.ro/~nodeacj/download.php?f=162-esh-abb-1279-Final.pdf#page=1 .
The determinant criterion is independence in dimension two. -/
namespace LeanMathProofs.Range0401_0450.N0436
abbrev V := ℝ×ℝ
def scale (a : ℝ) (x : V) : V := (a*x.1,a*x.2)
structure OSpace where
  orth : V→V→Prop
  zero : ∀ x, orth 0 x ∧ orth x 0
  indep : ∀ x y, x≠0 → y≠0 → orth x y → x.1*y.2-x.2*y.1≠0
  hom : ∀ x y a b, orth x y → orth (scale a x) (scale b y)
  thales : ∀ x l, 0≤l → ∃ y, orth x y ∧ orth (x+y) (scale l x-y)
variable (O : OSpace)
theorem orthSelf (x : V) : O.orth x x ↔ x=0 := by
  constructor
  · intro h; by_contra hn
    exact O.indep x x hn hn h (by ring)
  · rintro rfl; exact (O.zero 0).1
noncomputable def model : OSpace where
  orth := fun x y => x.1*y.1+x.2*y.2=0
  zero := by intro x; simp
  indep := by
    intro x y hx hy hp hd
    have e : (x.1*y.1+x.2*y.2)^2+(x.1*y.2-x.2*y.1)^2=(x.1^2+x.2^2)*(y.1^2+y.2^2) := by ring
    have xp : 0<x.1^2+x.2^2 := by
      by_contra! h
      apply hx; apply Prod.ext
      · change x.1=0; nlinarith [sq_nonneg x.2]
      · change x.2=0; nlinarith [sq_nonneg x.1]
    have yp : 0<y.1^2+y.2^2 := by
      by_contra! h
      apply hy; apply Prod.ext
      · change y.1=0; nlinarith [sq_nonneg y.2]
      · change y.2=0; nlinarith [sq_nonneg y.1]
    rw [hp,hd] at e
    nlinarith [mul_pos xp yp]
  hom := by
    intro x y a b h
    change (a*x.1)*(b*y.1)+(a*x.2)*(b*y.2)=0
    calc
      _ = a*b*(x.1*y.1+x.2*y.2) := by ring
      _ = 0 := by rw [h,mul_zero]
  thales := by
    intro x l hl
    refine ⟨(-Real.sqrt l*x.2,Real.sqrt l*x.1), ?_, ?_⟩
    · dsimp; ring
    · change (x.1 + -Real.sqrt l*x.2)*(l*x.1- -Real.sqrt l*x.2)+(x.2+Real.sqrt l*x.1)*(l*x.2-Real.sqrt l*x.1)=0
      calc
        _ = (l-(Real.sqrt l)^2)*(x.1^2+x.2^2) := by ring
        _ = 0 := by rw [Real.sq_sqrt hl,sub_self,zero_mul]
#print axioms orthSelf
#print axioms model
end LeanMathProofs.Range0401_0450.N0436
