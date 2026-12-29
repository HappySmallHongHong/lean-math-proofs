import Mathlib.Tactic
namespace LeanMathProofs.Range0301_0350.N0329
-- Base-10 sequence consisting of n copies of digit 3.
def repThree : ℕ → ℤ
  | 0 => 0
  | n+1 => 10*repThree n+3
private theorem repThree_eq (n : ℕ) : 3*repThree n=10^n-1 := by
  induction n with
  | zero => norm_num [repThree]
  | succ n ih =>
    simp only [repThree,pow_succ]
    linarith only [ih]
private theorem exactPower (k : ℕ) :
    ∃ a : ℤ, 10^(3^k:ℕ) - 1=(3:ℤ)^(k+2)*a ∧ a%3=1 := by
  induction k with
  | zero => exact ⟨1,by norm_num,by decide⟩
  | succ k ih =>
    obtain ⟨a,ha,hm⟩:=ih
    let X : ℤ:=10^(3^k:ℕ)
    let b : ℤ:=3^(k+1)*a
    have hX : X-1=3*b := by
      change X-1=3*((3:ℤ)^(k+1)*a)
      rw [show X-1=(3:ℤ)^(k+2)*a from ha,pow_succ]
      ring
    have hfac : X^2+X+1=3*(1+3*b+3*b^2) := by
      have hxe : X=1+3*b := by linarith
      rw [hxe]; ring
    refine ⟨a*(1+3*b+3*b^2),?_,?_⟩
    · rw [pow_succ (3:ℕ) k,pow_mul]
      change X^3-1=(3:ℤ)^(k+1+2)*(a*(1+3*b+3*b^2))
      calc
        X^3-1=(X-1)*(X^2+X+1) := by ring
        _=(3:ℤ)^(k+2)*a*(3*(1+3*b+3*b^2)) := by rw [hfac]; rw [show X-1=(3:ℤ)^(k+2)*a from ha]
        _=(3:ℤ)^(k+1+2)*(a*(1+3*b+3*b^2)) := by
          rw [show k+1+2=k+2+1 by omega,pow_succ]; ring
    · rw [Int.mul_emod]
      have he : (1+3*b+3*b^2)%3=1 := by omega
      rw [hm,he]; decide
set_option maxRecDepth 1024
set_option maxHeartbeats 1000000
theorem solution (k : ℕ) :
    ((3:ℤ)^(k+1)∣repThree (3^k)) ∧ ¬((3:ℤ)^(k+2)∣repThree (3^k)) := by
  obtain ⟨a,ha,hm⟩:=exactPower k
  have h := repThree_eq (3^k)
  rw [ha,pow_succ (3:ℤ) (k+1)] at h
  have hr : repThree (3^k)=(3:ℤ)^(k+1)*a := by nlinarith only [h]
  constructor
  · exact ⟨a,hr⟩
  · rintro ⟨b,hb⟩
    rw [pow_succ (3:ℤ) (k+1)] at hb
    have he : (3:ℤ)^(k+1)*(a-3*b)=0 := by nlinarith only [hr,hb]
    rcases mul_eq_zero.mp he with he|he
    · exact (pow_ne_zero _ (by norm_num)) he
    · omega
theorem contest : ((3:ℤ)^2014∣repThree (3^2013)) ∧ ¬((3:ℤ)^2015∣repThree (3^2013)) :=
  solution 2013
#print axioms contest
end LeanMathProofs.Range0301_0350.N0329
