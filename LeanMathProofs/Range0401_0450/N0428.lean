import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! González-Caballero et al., New measures of similarity based on fuzzy
implications, Definition 13, https://digibuo.uniovi.es/dspace/bitstream/10651/46270/1/New_measures.pdf#page=5 .
Two-coordinate specialization. A similarity need not satisfy metric
or transitivity axioms. Nested intervals give a uniform lower bound. -/
namespace LeanMathProofs.Range0401_0450.N0428
abbrev Fuzzy := {x : ℝ×ℝ // (0≤x.1 ∧ x.1≤1) ∧ (0≤x.2 ∧ x.2≤1)}
def leF (x y : Fuzzy) := x.val.1≤y.val.1 ∧ x.val.2≤y.val.2
structure Sim where
  E : Fuzzy→Fuzzy→ℝ
  range : ∀ x y, 0≤E x y ∧ E x y≤1
  refl : ∀ x, E x x=1
  sym : ∀ x y, E x y=E y x
  mono : ∀ x y z, leF x y→leF y z→E x z≤E x y ∧ E x z≤E y z
theorem nested (S : Sim) (a b c d : Fuzzy) (hab : leF a b) (hbc : leF b c) (hcd : leF c d) :
    S.E a d≤S.E b c := by
  have hbd : leF b d := ⟨hbc.1.trans hcd.1,hbc.2.trans hcd.2⟩
  exact (S.mono a b d hab hbd).2.trans (S.mono b c d hbc hcd).1
noncomputable def model : Sim where
  E := fun x y => 1-(|x.val.1-y.val.1|+|x.val.2-y.val.2|)/2
  range := by
    intro x y
    have h1 : |x.val.1-y.val.1|≤1 := abs_le.mpr ⟨by linarith [x.property.1.1,y.property.1.2],by linarith [x.property.1.2,y.property.1.1]⟩
    have h2 : |x.val.2-y.val.2|≤1 := abs_le.mpr ⟨by linarith [x.property.2.1,y.property.2.2],by linarith [x.property.2.2,y.property.2.1]⟩
    constructor <;> linarith [abs_nonneg (x.val.1-y.val.1),abs_nonneg (x.val.2-y.val.2)]
  refl := by intro x; simp
  sym := by intro x y; rw [abs_sub_comm x.val.1 y.val.1,abs_sub_comm x.val.2 y.val.2]
  mono := by
    intro x y z h k
    rw [abs_of_nonpos (sub_nonpos.mpr (h.1.trans k.1)),abs_of_nonpos (sub_nonpos.mpr (h.2.trans k.2)),
      abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr h.2),
      abs_of_nonpos (sub_nonpos.mpr k.1),abs_of_nonpos (sub_nonpos.mpr k.2)]
    constructor <;> linarith [h.1,h.2,k.1,k.2]
#print axioms nested
#print axioms model
end LeanMathProofs.Range0401_0450.N0428
