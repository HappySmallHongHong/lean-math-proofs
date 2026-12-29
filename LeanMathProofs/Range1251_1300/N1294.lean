import Mathlib.Tactic
import Mathlib.Data.Fintype.Prod
namespace LeanMathProofs.Range1251_1300.N1294
/-! UKMT Cayley2022 question 6. Nine objects identified by colour and label in Fin 3×Fin 3. Ordered towers of three distinct objects; avoid all-same/all-distinct in either attribute.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Cayley_2022_Paper-1.pdf#page=3 -/
abbrev Stone := Fin 3 × Fin 3
abbrev mixed (a b c : Fin 3) : Prop := ¬(a=b ∧ b=c) ∧ ¬(a≠b ∧ a≠c ∧ b≠c)
def towers : Finset (Stone × Stone × Stone) :=
  (Finset.univ : Finset (Stone × Stone × Stone)).filter (fun (a,b,c) =>
    a≠b ∧ a≠c ∧ b≠c ∧ mixed a.1 b.1 c.1 ∧ mixed a.2 b.2 c.2)
theorem membership (a b c : Stone) :
    (a,b,c)∈towers ↔ a≠b ∧ a≠c ∧ b≠c ∧ mixed a.1 b.1 c.1 ∧ mixed a.2 b.2 c.2 := by
  simp [towers]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem count : towers.card=216 := by decide
#print axioms membership
#print axioms count
end LeanMathProofs.Range1251_1300.N1294
