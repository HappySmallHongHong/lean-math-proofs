import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Pigou–Dalton redistributive transfer, anonymity and scale invariance,
with equality normalization; two-person positive-income scope.
https://library.eprcug.org/assets/documents/1787038808.pdf#page=24 .
Derive monotonicity in the relative richest share at fixed total. -/
namespace LeanMathProofs.Range0551_0600.N0557
abbrev Income := {x : ℝ×ℝ // 0<x.1∧0<x.2}
noncomputable def swap (x : Income) : Income := ⟨(x.val.2,x.val.1),⟨x.property.2,x.property.1⟩⟩
noncomputable def scale (x : Income) (a : ℝ) (h : 0<a) : Income :=
 ⟨(a*x.val.1,a*x.val.2),⟨mul_pos h x.property.1,mul_pos h x.property.2⟩⟩
noncomputable def transfer (x : Income) (d : ℝ) (h : 0≤d) (k : 2*d≤x.val.2-x.val.1) : Income :=
 ⟨(x.val.1+d,x.val.2-d),⟨by dsimp; linarith [x.property.1],by dsimp; linarith [x.property.1,x.property.2]⟩⟩
structure IE where
  I : Income→ℝ
  nonneg : ∀ x,0≤I x
  equality : ∀ x,I x=0↔x.val.1=x.val.2
  anonymity : ∀ x,I (swap x)=I x
  homogeneous : ∀ x a h,I (scale x a h)=I x
  redistribution : ∀ x d h k,I (transfer x d h k)≤I x
theorem fixedTotal (P : IE) (x y : Income) (h : x.val.1+x.val.2=y.val.1+y.val.2)
    (hx : x.val.1≤y.val.1) (hy : y.val.1≤y.val.2) : P.I y≤P.I x := by
  have hp : 0≤y.val.1-x.val.1 := sub_nonneg.mpr hx
  have hk : 2*(y.val.1-x.val.1)≤x.val.2-x.val.1 := by linarith
  have e : transfer x (y.val.1-x.val.1) hp hk=y := by
    apply Subtype.ext; apply Prod.ext <;> dsimp [transfer] <;> linarith
  rw [←e]; exact P.redistribution _ _ _ _
noncomputable def model : IE where
  I := fun x=>|x.val.1-x.val.2|/(x.val.1+x.val.2)
  nonneg := fun x=>div_nonneg (abs_nonneg _) (by linarith [x.property.1,x.property.2])
  equality := by
    intro x
    have h : x.val.1+x.val.2≠0 := ne_of_gt (by linarith [x.property.1,x.property.2])
    rw [div_eq_zero_iff,or_iff_left h,abs_eq_zero,sub_eq_zero]
  anonymity := by intro x; dsimp [swap]; rw [abs_sub_comm,add_comm]
  homogeneous := by
    intro x a ha; dsimp [scale]
    rw [← mul_sub,abs_mul,abs_of_pos ha,← mul_add]
    field_simp [ne_of_gt ha,ne_of_gt (by linarith [x.property.1,x.property.2] : 0<x.val.1+x.val.2)]; ring
  redistribution := by
    intro x d hd hk; dsimp [transfer]
    have e : x.val.1+d+(x.val.2-d)=x.val.1+x.val.2 := by ring
    rw [e,abs_of_nonpos (by linarith : x.val.1+d-(x.val.2-d)≤0),abs_of_nonpos (by linarith : x.val.1-x.val.2≤0)]
    exact (div_le_div_iff_of_pos_right (by linarith [x.property.1,x.property.2])).mpr (by linarith)
#print axioms fixedTotal
#print axioms model
end LeanMathProofs.Range0551_0600.N0557
