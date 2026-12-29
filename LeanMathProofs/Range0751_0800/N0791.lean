import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
/-! Bamberg–Fawcett–Lansdown, Bruck nets and partial Sherk planes,
https://arxiv.org/pdf/1601.07231, §1 A*, B1–B5 and Lemma 3.4.
-/
namespace LeanMathProofs.Range0751_0800.N0791
variable {P L : Type*} (I : P → L → Prop) (perp : L → L → Prop)
structure IsSherk : Prop where
  aStar : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l=m
  b1 : ∀ l m, perp l m → perp m l
  b2 : ∀ l m, perp l m → ∃ p, I p l ∧ I p m
  b3 : ∀ p l, ∃ m, I p m ∧ perp m l
  b4 : ∀ p l, I p l → ∃ m, I p m ∧ perp m l ∧
    ∀ m', I p m' → perp m' l → m'=m
  b5 : ∃ x y z, perp x y ∧ ¬ perp x z ∧ ¬ perp y z ∧
    ¬ ∃ p, I p x ∧ I p y ∧ I p z

-- Lemma 3.4: distinct source points on a nonperpendicular line
-- have distinct perpendiculars and distinct intersections with the target line.
theorem perpendicular_injection (h : IsSherk I perp) {l m g k : L} {p q : P}
    (hpq : p≠q) (hpl : I p l) (hql : I q l) (hn : ¬ perp l m)
    (hpg : I p g) (hqk : I q k) (hgm : perp g m) (hkm : perp k m) :
    g≠k ∧ ∀ r s : P, I r g → I r m → I s k → I s m → r≠s := by
  have hgk : g≠k := by
    intro he
    subst k
    have hg := h.aStar p q hpq l g hpl hql hpg hqk
    exact hn (hg.symm ▸ hgm)
  refine ⟨hgk,?_⟩
  intro r s hrg hrm hsk hsm he
  subst s
  obtain ⟨u,_,_,hu⟩ := h.b4 r m hrm
  exact hgk ((hu g hrg hgm).trans (hu k hsk hkm).symm)

-- Affine plane of order 3, directions (vertical,horizontal,diagonal,antidiagonal)
-- with fixed-point-free pairing of directions 0↔1, 2↔3.
def inc (p : Fin 9) (l : Fin 12) : Prop :=
  let x := p.val/3
  let y := p.val%3
  let b := l.val%3
  (l.val/3=0 ∧ x=b) ∨ (l.val/3=1 ∧ y=b) ∨
  (l.val/3=2 ∧ (x+y)%3=b) ∨ (l.val/3=3 ∧ (y+3-x)%3=b)
def perpendicular (l m : Fin 12) : Prop :=
  (l.val/3=0 ∧ m.val/3=1) ∨ (l.val/3=1 ∧ m.val/3=0) ∨
  (l.val/3=2 ∧ m.val/3=3) ∨ (l.val/3=3 ∧ m.val/3=2)

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
theorem affine_model : IsSherk inc perpendicular where
  aStar := by unfold inc; decide
  b1 := by unfold perpendicular; decide
  b2 := by unfold inc perpendicular; decide
  b3 := by unfold inc perpendicular; decide
  b4 := by unfold inc perpendicular; decide
  b5 := by unfold inc perpendicular; decide

#print axioms perpendicular_injection
#print axioms affine_model
end LeanMathProofs.Range0751_0800.N0791
