import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Hutchens-style segregation axioms P1, P4, P6, P7 as stated in
Measuring Segregation When Hierarchy Matters,
https://repec.iza.org/dp6667.pdf#page=11 .
Scope: two demographic types and two occupations, positive type totals,
fixed equal hierarchy. Shares are normalized, implementing P1.
P4 type symmetry, P6 occupational symmetry, P7 disequalizing movement.
No claim of the seven-axiom characterization or arbitrary hierarchy. -/
namespace LeanMathProofs.Range0501_0550.N0547
abbrev Share := {p : ℝ // 0≤p∧p≤1}
noncomputable def compl (p : Share) : Share :=
  ⟨1-p.val,⟨by linarith [p.property.2],by linarith [p.property.1]⟩⟩
structure Index where
  I : Share→Share→ℝ
  range : ∀ p q,0≤I p q∧I p q≤1
  types : ∀ p q,I p q=I q p
  occupations : ∀ p q,I (compl p) (compl q)=I p q
  movement : ∀ p q r,r.val≤p.val→p.val≤q.val→I p q≤I r q
noncomputable def share (a b : ℝ) (ha:0≤a) (hb:0≤b) (h:0<a+b) : Share :=
  ⟨a/(a+b),⟨div_nonneg ha (le_of_lt h),(div_le_iff₀ h).mpr (by linarith)⟩⟩
theorem independentScale (a b c d s t : ℝ) (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d)
    (h1:0<a+b) (h2:0<c+d) (hs:0<s) (ht:0<t) (J : Index) :
    J.I (share (s*a) (s*b) (mul_nonneg (le_of_lt hs) ha) (mul_nonneg (le_of_lt hs) hb) (by rw [←mul_add]; exact mul_pos hs h1))
      (share (t*c) (t*d) (mul_nonneg (le_of_lt ht) hc) (mul_nonneg (le_of_lt ht) hd) (by rw [←mul_add]; exact mul_pos ht h2)) =
    J.I (share a b ha hb h1) (share c d hc hd h2) := by
  have hscale (a b s : ℝ) (ha : 0≤a) (hb : 0≤b) (h : 0<a+b) (hs : 0<s) :
    share (s*a) (s*b) (mul_nonneg (le_of_lt hs) ha) (mul_nonneg (le_of_lt hs) hb) (by rw [←mul_add]; exact mul_pos hs h)=share a b ha hb h := by
    apply Subtype.ext; dsimp [share]
    rw [←mul_add]
    field_simp [ne_of_gt hs,ne_of_gt h]; ring
  rw [hscale a b s ha hb h1 hs,hscale c d t hc hd h2 ht]
theorem oppositeMovement (J : Index) (p q r : Share) (h1 : q.val≤p.val) (h2:p.val≤r.val) : J.I p q≤J.I r q := by
  rw [←J.occupations p q,←J.occupations r q]
  exact J.movement (compl p) (compl q) (compl r) (by dsimp [compl]; linarith) (by dsimp [compl]; linarith)
noncomputable def model : Index where
  I:=fun p q=>|p.val-q.val|
  range:=by intro p q; exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [p.property.1,q.property.2],by linarith [p.property.2,q.property.1]⟩⟩
  types:=fun _ _=>abs_sub_comm _ _
  occupations:=by
    intro p q
    dsimp [compl]
    have e : 1-p.val-(1-q.val)=-(p.val-q.val) := by ring
    rw [e,abs_neg]
  movement:=by
    intro p q r h k
    rw [abs_of_nonpos (sub_nonpos.mpr k),abs_of_nonpos (sub_nonpos.mpr (h.trans k))]
    linarith
#print axioms independentScale
#print axioms oppositeMovement
#print axioms model
end LeanMathProofs.Range0501_0550.N0547
