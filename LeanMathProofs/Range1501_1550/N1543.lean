import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1501_1550.N1543

-- Hassler, DML 18 (2026), Lemma 2.2 bijection on run parameters (not a list-level composition encoding).
def runParams (n p : ℕ) := {x : ℕ × ℕ × ℕ // 1≤x.2.1 ∧ x.2.1<p ∧ 1≤x.2.2 ∧ p*x.1+x.2.1+x.2.2=n}
def residues (n p : ℕ) := Subtype (fun m : ℕ => 1 ≤ m ∧ m ≤ n ∧ 0 < (n-m)%p)
def runBijection (n p : ℕ) (hp : 0<p) : runParams n p ≃ residues n p where
  toFun x := ⟨x.1.2.2, by
    rcases x.property with ⟨hi,hi',hm,hn⟩
    refine ⟨hm, by omega, ?_⟩
    have eq : n-x.1.2.2=p*x.1.1+x.1.2.1 := by omega
    rw [eq,Nat.mul_add_mod,Nat.mod_eq_of_lt hi']
    omega⟩
  invFun m := ⟨((n-m.1)/p,(n-m.1)%p,m.1), by
    rcases m.property with ⟨hm,hn,hr⟩
    change 1 ≤ (n-m.1)%p ∧ (n-m.1)%p < p ∧ 1 ≤ m.1 ∧ p*((n-m.1)/p)+(n-m.1)%p+m.1=n
    refine ⟨Nat.succ_le_of_lt hr,Nat.mod_lt _ hp,hm,?_⟩
    rw [Nat.div_add_mod,Nat.sub_add_cancel hn]⟩
  left_inv x := by
    rcases x.property with ⟨hi,hi',hm,hn⟩
    apply Subtype.ext
    rcases x with ⟨⟨k,i,m⟩,hx⟩
    dsimp at *
    have eq : n-m=p*k+i := by omega
    rw [eq,Nat.mul_add_mod,Nat.mod_eq_of_lt hi']
    have hq : (p*k+i)/p=k := by
      rw [Nat.mul_add_div hp,Nat.div_eq_of_lt hi',add_zero]
    rw [hq]
  right_inv m := by apply Subtype.ext; rfl

#print axioms runBijection

end LeanMathProofs.Range1501_1550.N1543
