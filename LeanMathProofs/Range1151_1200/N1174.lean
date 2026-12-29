import Mathlib.Tactic
/-! CMS COMC 2008 A5, exam p.2.
https://cms.math.ca/wp-content/uploads/2024/06/comc2008-exam-en.pdf#page=2 -/
namespace LeanMathProofs.Range1151_1200.N1174
theorem classification (p q r s:ℤ) :
    (q=p+1 ∧ r=q+1 ∧ s=r+1 ∧ (p:ℚ)/2+(q:ℚ)/3+(r:ℚ)/4=s) ↔
    p=26 ∧ q=27 ∧ r=28 ∧ s=29 := by
  constructor
  · rintro ⟨hq,hr,hs,he⟩
    have hq':(q:ℚ)=(p:ℚ)+1 := by exact_mod_cast hq
    have hr':(r:ℚ)=(q:ℚ)+1 := by exact_mod_cast hr
    have hs':(s:ℚ)=(r:ℚ)+1 := by exact_mod_cast hs
    have hp:(p:ℚ)=26 := by linarith
    have hp' : p=26 := by exact_mod_cast hp
    omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num
#print axioms classification
end LeanMathProofs.Range1151_1200.N1174
