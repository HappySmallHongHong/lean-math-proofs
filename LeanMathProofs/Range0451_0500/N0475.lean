import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024FermatContest.html
Q22. Four mutually distinct integers from 1 through 10.
Maximize ac+bd-ad-bc. -/
namespace LeanMathProofs.Range0451_0500.N0475
def config (a b c d : ℤ) : Prop :=
  1≤a ∧ a≤10 ∧ 1≤b ∧ b≤10 ∧ 1≤c ∧ c≤10 ∧ 1≤d ∧ d≤10 ∧
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d
theorem upper (a b c d : ℤ) (h : config a b c d) :
    a*c+b*d-a*d-b*c≤64 := by
  obtain ⟨ha1,ha2,hb1,hb2,hc1,hc2,hd1,hd2,hab,hac,had,hbc,hbd,hcd⟩:=h
  have h1 : (a-b)*(c-d)≤64 := by
    by_cases hab9 : 8<a-b
    · have hca : c≤9 := by omega
      have hda : 2≤d := by omega
      have hcd7 : c-d≤7 := by omega
      have hab0 : 0≤a-b := by omega
      have hab10 : a-b≤9 := by omega
      nlinarith [mul_nonneg hab0 (show 0≤7-(c-d) by omega)]
    · by_cases hba9 : a-b < -8
      · have hcd7 : d-c≤7 := by omega
        have hba0 : 0≤b-a := by omega
        nlinarith [mul_nonneg hba0 (show 0≤7-(d-c) by omega)]
      · by_cases hcd9 : 8<c-d
        · have hab7 : a-b≤7 := by omega
          have hcd0 : 0≤c-d := by omega
          nlinarith [mul_nonneg hcd0 (show 0≤7-(a-b) by omega)]
        · by_cases hdc9 : c-d < -8
          · have hba7 : b-a≤7 := by omega
            have hdc0 : 0≤d-c := by omega
            nlinarith [mul_nonneg hdc0 (show 0≤7-(b-a) by omega)]
          · by_cases hs : 0≤a-b
            · nlinarith [mul_nonneg hs (show 0≤8-(c-d) by omega)]
            · nlinarith [mul_nonneg (show 0≤b-a by omega) (show 0≤8-(d-c) by omega)]
  nlinarith
theorem optimum : (∃ a b c d, config a b c d ∧ a*c+b*d-a*d-b*c=64) ∧
    (∀ a b c d,config a b c d → a*c+b*d-a*d-b*c≤64) := by
  exact ⟨⟨9,1,10,2,by unfold config; decide,by decide⟩,upper⟩
#print axioms upper
#print axioms optimum
end LeanMathProofs.Range0451_0500.N0475
