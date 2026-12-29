import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0707
def grime (n : Fin 99) : Prop :=
  ∀ ab : Fin 9 × Fin 9, (10*(ab.1.val+1)+1)*(10*(ab.2.val+1)+1) ≠ 10*(n.val+1)+1
instance (n : Fin 99) : Decidable (grime n) := by unfold grime; infer_instance
theorem count : (Finset.univ.filter (fun n : Fin 99 => grime n)).card=87 := by decide +kernel
theorem bounds (n a b : ℕ) (hn : n≤99) (ha : 0<a) (hb : 0<b)
    (h : (10*a+1)*(10*b+1)=10*n+1) : a≤9 ∧ b≤9 := by
  have h1 : 11*(10*a+1)≤(10*a+1)*(10*b+1) := by
    rw [mul_comm 11]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : 11*(10*b+1)≤(10*a+1)*(10*b+1) := by
    exact Nat.mul_le_mul_right _ (by omega)
  omega
theorem characterization (n : Fin 99) : grime n ↔
    ¬ ∃ a b : ℕ, 0<a ∧ 0<b ∧ (10*a+1)*(10*b+1)=10*(n.val+1)+1 := by
  unfold grime
  constructor
  · intro h ⟨a,b,ha,hb,he⟩
    obtain ⟨h1,h2⟩ := bounds (n.val+1) a b (by omega) ha hb he
    let x : Fin 9 := ⟨a-1,by omega⟩
    let y : Fin 9 := ⟨b-1,by omega⟩
    apply h (x,y)
    have hx : x.val+1=a := by dsimp [x]; omega
    have hy : y.val+1=b := by dsimp [y]; omega
    simpa [hx,hy] using he
  · intro h p he
    exact h ⟨p.1.val+1,p.2.val+1,by omega,by omega,he⟩
#print axioms count
#print axioms bounds
#print axioms characterization
end LeanMathProofs.Range0701_0750.N0707
