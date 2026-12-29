import Mathlib.Tactic
/-! CMS COMC 2003 A8 exam p.3. Complete triple classification.
https://cms.math.ca/wp-content/uploads/2024/06/comc2003-exam-en.pdf#page=3 -/
namespace LeanMathProofs.Range1151_1200.N1168
def good (k l m:ℕ):Prop :=
  0<k ∧ 0<l ∧ 0<m ∧ k+l+m=97 ∧ 4*(k:ℚ)/5+5*(l:ℚ)/6+6*(m:ℚ)/7=82
def sols:Finset (ℕ×ℕ×ℕ):={(5,36,56),(10,24,63),(15,12,70)}
theorem classify (k l m:ℕ) : good k l m ↔ (k,l,m)∈sols := by
  constructor
  · rintro ⟨hk,hl,hm,hs,hw⟩
    have hs' : (k:ℚ)+(l:ℚ)+(m:ℚ)=97 := by exact_mod_cast hs
    have eqQ : 12*(k:ℚ)+5*(l:ℚ)=240 := by linarith
    have eqN : 12*k+5*l=240 := by exact_mod_cast eqQ
    have hkd : k%5=0 := by omega
    have hkb:k≤19 := by omega
    have hcases:k=5∨k=10∨k=15 := by omega
    rcases hcases with rfl|rfl|rfl <;> simp [sols] <;> omega
  · intro h
    simp [sols] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num [good]
theorem count : sols.card=3 := by decide
#print axioms classify
#print axioms count
end LeanMathProofs.Range1151_1200.N1168
