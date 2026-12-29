import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1439

def compromise (v s r : ℝ) := v*s+(1-v)*r

 theorem rank_switch (sA rA sB rB v : ℝ) (hs : sA < sB) (hr : rB < rA) : compromise v sA rA < compromise v sB rB ↔ (rA-rB)/(sB-sA+rA-rB) < v := by
  have hd : 0 < sB-sA+rA-rB := by linarith
  unfold compromise
  rw [div_lt_iff₀ hd]
  constructor <;> intro h <;> nlinarith only [h]

 theorem normalized_tradeoff : compromise (1/4) 0 1 > compromise (1/4) 1 0 ∧ compromise (3/4) 0 1 < compromise (3/4) 1 0 := by
  norm_num [compromise]

#print axioms rank_switch
#print axioms normalized_tradeoff

end LeanMathProofs.Range1401_1450.N1439
