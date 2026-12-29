import Mathlib.Tactic
/-! CMS COMC 2004 B4(a), exam p.3. Actual difference-sequence and termination.
https://cms.math.ca/wp-content/uploads/2024/06/comc2004-exam-en.pdf#page=3 -/
namespace LeanMathProofs.Range1151_1200.N1171
def terms (B:ℤ):ℕ→ℤ
  | 0=>150
  | 1=>B
  | n+2=>terms B n-terms B (n+1)
def valid (B:ℤ) (n:ℕ):Prop := 0<B ∧ 2≤n ∧ (∀ i<n,0≤terms B i) ∧ terms B n<0
theorem atMostEight (B:ℤ) (n:ℕ) (h:valid B n) : n≤8 := by
  obtain ⟨_,_,hn,_⟩:=h
  by_contra! hh
  have h7:=hn 7 (by omega)
  have h8:=hn 8 (by omega)
  norm_num [terms] at h7 h8
  omega
theorem unique (B:ℤ) (h:valid B 8) : B=93 := by
  obtain ⟨_,_,hn,_⟩:=h
  have h6:=hn 6 (by decide)
  have h7:=hn 7 (by decide)
  norm_num [terms] at h6 h7
  omega
theorem attained : valid 93 8 := by
  refine ⟨by decide,by decide,?_,by norm_num [terms]⟩
  intro i hi
  interval_cases i <;> norm_num [terms]
#print axioms atMostEight
#print axioms unique
#print axioms attained
end LeanMathProofs.Range1151_1200.N1171
