import Mathlib.Tactic
/-! CMS COMC 2023 B1, official solutions p.5.
https://cms.math.ca/wp-content/uploads/2024/01/comc2023-official-solutions-en.pdf#page=5
Four uniformly sampled moves, with consecutive moves distinct. Encode as cardinality ratio. -/
namespace LeanMathProofs.Range0901_0950.N0936
abbrev Path := Fin 4 × Fin 4 × Fin 4 × Fin 4
def legal (p : Path) : Bool := p.1 != p.2.1 && p.2.1 != p.2.2.1 && p.2.2.1 != p.2.2.2
def dx (d : Fin 4) : ℤ := if d=0 then 1 else if d=1 then -1 else 0
def dy (d : Fin 4) : ℤ := if d=2 then 1 else if d=3 then -1 else 0
def hit (p : Path) : Bool := decide
    (dx p.1 + dx p.2.1 + dx p.2.2.1 + dx p.2.2.2 = 2 ∧
    dy p.1 + dy p.2.1 + dy p.2.2.1 + dy p.2.2.2 = 2)
def paths : Finset Path := Finset.univ.filter fun p => legal p
def successful : Finset Path := paths.filter fun p => hit p
theorem counts : paths.card = 108 ∧ successful.card = 2 := by decide
theorem probability : (successful.card : ℚ) / paths.card = 1/54 := by
  rw [counts.1,counts.2]; norm_num
#print axioms counts
#print axioms probability
end LeanMathProofs.Range0901_0950.N0936
