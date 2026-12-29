import Mathlib

namespace LeanMathProofs.Range1551_1600.N1583

theorem word_value (s e t h a m : ℝ)
    (hs : s+e+t=2) (hh : h+a+t=7)
    (ht : t+a+s+t+e=3) (hm : m+a+t=4) :
    m+a+t+h=10 := by linarith

theorem compatible : ∃ s e t h a m : ℝ,
    s+e+t=2 ∧ h+a+t=7 ∧ t+a+s+t+e=3 ∧ m+a+t=4 := by
  exact ⟨1,1,0,6,1,3,by norm_num⟩

#print axioms word_value
#print axioms compatible

end LeanMathProofs.Range1551_1600.N1583
