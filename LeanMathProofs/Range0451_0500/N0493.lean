import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Fisher/Diewert price index tests, fixed basket Lowe index scope,
https://www.elibrary.imf.org/display/book/9789221136996/C01.xml .
Two commodities, strictly positive prices/basket; selected compatible
tests identity, proportionality, dimensional invariance, time reversal,
monotonicity and circularity for a fixed basket, not quantity factor
reversal. -/
namespace LeanMathProofs.Range0451_0500.N0493
abbrev Pos := {p : ℝ×ℝ // 0<p.1∧0<p.2}
noncomputable def scale (a : ℝ) (ha : 0<a) (p : Pos) : Pos :=
  ⟨(a*p.val.1,a*p.val.2),⟨mul_pos ha p.property.1,mul_pos ha p.property.2⟩⟩
noncomputable def units (u p : Pos) : Pos :=
  ⟨(u.val.1*p.val.1,u.val.2*p.val.2),⟨mul_pos u.property.1 p.property.1,mul_pos u.property.2 p.property.2⟩⟩
noncomputable def inverseUnits (u w : Pos) : Pos :=
  ⟨(w.val.1/u.val.1,w.val.2/u.val.2),⟨div_pos w.property.1 u.property.1,div_pos w.property.2 u.property.2⟩⟩
structure PI where
  idx : Pos→Pos→Pos→ℝ
  pos : ∀ w p q,0<idx w p q
  identity : ∀ w p,idx w p p=1
  prop : ∀ w p a ha,idx w p (scale a ha p)=a
  dimension : ∀ w p q u,idx (inverseUnits u w) (units u p) (units u q)=idx w p q
  reversal : ∀ w p q,idx w p q*idx w q p=1
  mono : ∀ w p q r,q.val.1≤r.val.1→q.val.2≤r.val.2→idx w p q≤idx w p r
  circular : ∀ w p q r,idx w p q*idx w q r=idx w p r
theorem referenceChange (I : PI) (w p q r : Pos) :
    I.idx w p q=I.idx w r q/I.idx w r p := by
  apply (eq_div_iff (ne_of_gt (I.pos w r p))).mpr
  rw [mul_comm,I.circular]
noncomputable def value (w p : Pos) := w.val.1*p.val.1+w.val.2*p.val.2
theorem valuePos (w p : Pos) : 0<value w p := add_pos (mul_pos w.property.1 p.property.1) (mul_pos w.property.2 p.property.2)
theorem valueScale (w p : Pos) (a : ℝ) (h : 0<a) : value w (scale a h p)=a*value w p := by unfold value scale; dsimp; ring
theorem valueUnit (w p u : Pos) : value (inverseUnits u w) (units u p)=value w p := by
  unfold value inverseUnits units; dsimp
  field_simp [ne_of_gt u.property.1,ne_of_gt u.property.2] ; ring
noncomputable def model : PI where
  idx := fun w p q=>value w q/value w p
  pos := fun w p q=>div_pos (valuePos w q) (valuePos w p)
  identity := fun w p=>div_self (ne_of_gt (valuePos w p))
  prop := by intro w p a ha; rw [valueScale]; field_simp [ne_of_gt (valuePos w p)]
  dimension := by intro w p q u; rw [valueUnit,valueUnit]
  reversal := by intro w p q; field_simp [ne_of_gt (valuePos w p),ne_of_gt (valuePos w q)]
  mono := by
    intro w p q r h k
    apply (div_le_div_iff_of_pos_right (valuePos w p)).mpr
    exact add_le_add (mul_le_mul_of_nonneg_left h (le_of_lt w.property.1)) (mul_le_mul_of_nonneg_left k (le_of_lt w.property.2))
  circular := by intro w p q r; field_simp [ne_of_gt (valuePos w p),ne_of_gt (valuePos w q)] ; ring
#print axioms referenceChange
#print axioms model
end LeanMathProofs.Range0451_0500.N0493
