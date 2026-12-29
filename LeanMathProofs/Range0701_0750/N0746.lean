import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0746
theorem solutions (n m : ℕ) (hn : 0<n) :
    n^2+20^2=m^2 ↔ (n,m)=(15,25) ∨ (n,m)=(21,29) ∨ (n,m)=(48,52) ∨ (n,m)=(99,101) := by
  constructor
  · intro h
    have hmn : n<m := by nlinarith
    have hd : 0<m-n := by omega
    have e : (m-n)*(m+n)=400 := by
      have hh := Nat.sub_add_cancel (show n≤m by omega)
      nlinarith
    have hbd : m+n≤400 := by
      have h1 : 1≤m-n := by omega
      have h2 := Nat.mul_le_mul_right (m+n) h1
      omega
    have hsmall : m-n≤20 := by
      by_contra! hlt
      nlinarith
    have hfin : ∀ (a : Fin 21) (b : Fin 401), 0<a.val → a.val<b.val →
        a.val*b.val=400 → (b.val+a.val)%2=0 →
        ((b.val-a.val)/2,(b.val+a.val)/2)=(15,25) ∨
        ((b.val-a.val)/2,(b.val+a.val)/2)=(21,29) ∨
        ((b.val-a.val)/2,(b.val+a.val)/2)=(48,52) ∨
        ((b.val-a.val)/2,(b.val+a.val)/2)=(99,101) := by decide +kernel
    have hlt : m-n<m+n := by omega
    have hpar : (m+n+(m-n))%2=0 := by omega
    have hf := hfin ⟨m-n,by omega⟩ ⟨m+n,by omega⟩ hd hlt e hpar
    simp only at hf
    have h1 : (m+n-(m-n))/2=n := by omega
    have h2 : (m+n+(m-n))/2=m := by omega
    simpa [h1,h2] using hf
  · rintro (h|h|h|h) <;> injection h with h1 h2 <;> rw [h1,h2] <;> norm_num
#print axioms solutions
end LeanMathProofs.Range0701_0750.N0746
