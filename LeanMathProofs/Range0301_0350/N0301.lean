import Lean

/-! Latin bitrades, Cavenagh, Drápal, Hämäläinen,
https://arxiv.org/abs/0704.1730 .
Each of two disjoint partial Latin squares has the same three pair projections.
These axioms imply no occupied row has exactly one occupied cell.
-/
namespace LeanMathProofs.Range0301_0350.N0301
abbrev Trade (R C S : Type) := R → C → S → Prop

structure PartialLatin {R C S : Type} (T : Trade R C S) : Prop where
  cell : ∀ r c s t, T r c s → T r c t → s = t
  row : ∀ r c d s, T r c s → T r d s → c = d
  col : ∀ r q c s, T r c s → T q c s → r = q

structure Bitrade (R C S : Type) where
  a : Trade R C S
  b : Trade R C S
  latinA : PartialLatin a
  latinB : PartialLatin b
  disj : ∀ r c s, a r c s → ¬ b r c s
  nonempty : ∃ r c s, a r c s
  cells : ∀ r c, (∃ s, a r c s) ↔ ∃ s, b r c s
  rows : ∀ r s, (∃ c, a r c s) ↔ ∃ c, b r c s
  cols : ∀ c s, (∃ r, a r c s) ↔ ∃ r, b r c s

variable {R C S : Type} (B : Bitrade R C S)
theorem anotherCellInRow (r : R) (c : C) (s : S) (h : B.a r c s) :
    ∃ d t, d ≠ c ∧ t ≠ s ∧ B.a r d t := by
  obtain ⟨t, ht⟩ := (B.cells r c).mp ⟨s, h⟩
  have hts : t ≠ s := by
    intro e
    subst t
    exact B.disj r c s h ht
  obtain ⟨d, hd⟩ := (B.rows r t).mpr ⟨c, ht⟩
  have hdc : d ≠ c := by
    intro e
    subst d
    exact hts (B.latinA.cell r c t s hd h)
  exact ⟨d, t, hdc, hts, hd⟩

abbrev xorTrade (r c s : Bool) := s = Bool.xor r c
abbrev oppositeTrade (r c s : Bool) := s = !(Bool.xor r c)

def model : Bitrade Bool Bool Bool where
  a := xorTrade
  b := oppositeTrade
  latinA := ⟨by decide, by decide, by decide⟩
  latinB := ⟨by decide, by decide, by decide⟩
  disj := by decide
  nonempty := by decide
  cells := by decide
  rows := by decide
  cols := by decide

#print axioms anotherCellInRow
#print axioms model
end LeanMathProofs.Range0301_0350.N0301
