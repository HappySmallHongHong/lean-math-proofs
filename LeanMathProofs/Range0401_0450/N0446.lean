import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
namespace LeanMathProofs.Range0401_0450.N0446
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem oddDivisors :
    ∀ v : Fin 577, 0<v.val → v.val%2=1 → v.val∣576 → v.val=1∨v.val=3∨v.val=9 := by decide
theorem solution (m n : ℕ) (hm : 0<m) (hn : 0<n) (hodd : n%2=1) :
    (1:ℚ)/m+4/n=1/12 ↔ (m=588∧n=49)∨(m=204∧n=51)∨(m=76∧n=57) := by
  constructor
  · intro h
    have hm0 : (m:ℚ)≠0 := by exact_mod_cast (ne_of_gt hm)
    have hn0 : (n:ℚ)≠0 := by exact_mod_cast (ne_of_gt hn)
    field_simp [hm0,hn0] at h
    have he : m*n=12*n+48*m := by exact_mod_cast (show (m:ℚ)*(n:ℚ)=12*(n:ℚ)+48*(m:ℚ) by linarith)
    have hm12 : 12<m := by
      by_contra h'
      have hh := Nat.mul_le_mul_right n (show m≤12 by omega)
      omega
    have hn48 : 48<n := by
      by_contra h'
      have hh := Nat.mul_le_mul_left m (show n≤48 by omega)
      omega
    let u:=m-12
    let v:=n-48
    have hu : 0<u := by dsimp [u]; omega
    have hv : 0<v := by dsimp [v]; omega
    have hm' : m=u+12 := by dsimp [u]; omega
    have hn' : n=v+48 := by dsimp [v]; omega
    have huv : u*v=576 := by rw [hm',hn'] at he; nlinarith only [he]
    have hv576 : v≤576 := by
      have hh := Nat.mul_le_mul_right v (show 1≤u by omega)
      nlinarith only [hh,huv]
    let V : Fin 577 := ⟨v,by omega⟩
    have hV := oddDivisors V hv (by dsimp [V,v]; omega) ⟨u,by rw [mul_comm]; exact huv.symm⟩
    change v=1∨v=3∨v=9 at hV
    rcases hV with h|h|h <;> rw [h] at huv hn' <;> norm_num at huv hn' <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
#print axioms solution
end LeanMathProofs.Range0401_0450.N0446
