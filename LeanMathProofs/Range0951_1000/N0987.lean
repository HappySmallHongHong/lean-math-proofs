import Mathlib.Tactic
/-! CMS COMC 2024 A3, official solution pp.2–3.
https://cms.math.ca/wp-content/uploads/2025/01/COMC2024-official-solutions.pdf#page=2
Clothing colors: 0 red, 1 green, 2 blue, 3 grey. Exactly two pairs of distinct colors. -/
namespace LeanMathProofs.Range0951_1000.N0987
abbrev Outfit := Fin 4 × Fin 4 × Fin 4 × Fin 4
def allowed (o : Outfit) : Bool :=
    o.1 != 3 && o.2.1 != 2 && o.2.2.1 != 1 && o.2.2.2 != 0
def paired (o : Outfit) : Bool :=
    let a := o.1
    let b := o.2.1
    let c := o.2.2.1
    let d := o.2.2.2
    decide ((a=b ∧ c=d ∧ a≠c) ∨ (a=c ∧ b=d ∧ a≠b) ∨ (a=d ∧ b=c ∧ a≠b))
def outfits : Finset Outfit := Finset.univ.filter fun o => allowed o && paired o
theorem answer : outfits.card=12 := by decide
#print axioms answer
end LeanMathProofs.Range0951_1000.N0987
