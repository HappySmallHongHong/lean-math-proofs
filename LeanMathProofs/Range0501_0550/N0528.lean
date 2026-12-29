import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0528

/-- The nonnegative cardinalities of the eight disjoint Venn regions,
with the stated total and marginal cardinalities. -/
theorem survey (b r h br bh rh all none : ℕ)
    (hB : b+br+bh+all=30)
    (hR : r+br+rh+all=26)
    (hH : h+bh+rh+all=28)
    (hBR : br+all=12)
    (hRH : rh+all=8)
    (hAll : all=4) (hNone : none=2*bh)
    (hTotal : b+r+h+br+bh+rh+all+none=80) :
    bh=16 ∧ b+r+h=16 ∧ (b+r+h:ℚ)/80=1/5 := by
  have hb : bh=16 := by omega
  have hs : b+r+h=16 := by omega
  refine ⟨hb,hs,?_⟩
  have hsq : (b:ℚ)+r+h=16 := by exact_mod_cast hs
  rw [hsq]; norm_num

#print axioms survey
end LeanMathProofs.Range0501_0550.N0528
