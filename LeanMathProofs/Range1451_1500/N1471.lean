import Mathlib

namespace LeanMathProofs.Range1451_1500.N1471

-- Source: two secants PA/PX and PB/PY of C₂. PX=PA+AX=21,
-- 5·21=7·PY by power of a point; cosine rule in PAB gives cosine k.
theorem common_chord (p q k xy : ℝ) (hxy : 0<xy)
    (hpx : p=5+16) (hpow : 5*p=7*q)
    (hcos : 6^2=5^2+7^2-2*5*7*k)
    (hcos2 : xy^2=p^2+q^2-2*p*q*k) :
    p=21 ∧ q=15 ∧ k=19/35 ∧ xy=18 := by
  have hp : p=21 := by linarith
  have hq : q=15 := by linarith
  have hk : k=19/35 := by linarith
  rw [hp,hq,hk] at hcos2
  have he : (xy-18)*(xy+18)=0 := by nlinarith
  have hxy' : xy=18 := by rcases mul_eq_zero.mp he with h|h <;> linarith
  exact ⟨hp,hq,hk,hxy'⟩

theorem compatible_measurements :
    (21:ℝ)=5+16 ∧ 5*21=7*15 ∧ (6:ℝ)^2=5^2+7^2-2*5*7*(19/35) ∧
    (18:ℝ)^2=21^2+15^2-2*21*15*(19/35) := by norm_num

#print axioms common_chord
#print axioms compatible_measurements

end LeanMathProofs.Range1451_1500.N1471
