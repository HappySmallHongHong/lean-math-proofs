import Mathlib.Tactic
namespace LeanMathProofs.Range0351_0400.N0392
theorem solution (bound : ℕ) :
    ∃ x y : ℕ, bound<x ∧ 0<x ∧ x<y ∧ x^3+y^2∣x^2+y^3 := by
  let t : ℕ := bound+2
  have ht : 2≤t := by omega
  let x := t^5-t^2-1
  have ht2 : t≤t^2 := by nlinarith [Nat.mul_le_mul_left t (show 1≤t by omega)]
  have ht3 : t^3≥2*t^2 := by nlinarith [Nat.mul_le_mul_left (t^2) ht]
  have ht5 : t^5≥t^3+t^2 := by
    have h := Nat.mul_le_mul_left (t^3) (show 2≤t^2 by omega)
    nlinarith only [h,ht3]
  have hx : x>bound := by dsimp [x,t] at *; omega
  have hxe : x+t^2+1=t^5 := by dsimp [x]; omega
  let y:=t*x
  refine ⟨x,y,hx,by omega,?_,?_⟩
  · dsimp [y]
    have hh := Nat.mul_le_mul_right x ht
    omega
  · refine ⟨t^3-1,?_⟩
    have hpow : 1≤t^3 := by omega
    have hsub : t^3-1+1=t^3 := by omega
    have he : (x^3+y^2)*(t^3-1)+ (x^3+y^2)=x^2+y^3+(x^3+y^2) := by
      calc
        _=(x^3+y^2)*(t^3-1+1) := by ring
        _=(x^3+y^2)*t^3 := by rw [hsub]
        _=x^2+y^3+(x^3+y^2) := by
          change (x^3+(t*x)^2)*t^3=x^2+(t*x)^3+(x^3+(t*x)^2)
          calc
            _=(t*x)^3+x^2*t^5 := by ring
            _=(t*x)^3+x^2*(x+t^2+1) := by rw [hxe]
            _=x^2+(t*x)^3+(x^3+(t*x)^2) := by ring
    omega
#print axioms solution
end LeanMathProofs.Range0351_0400.N0392
