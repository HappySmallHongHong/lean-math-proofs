import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0710
lemma checkDigit (a b : Fin 10) (ha : 0<a.val)
    (h : a.val^2+10*b.val=b.val^2+10*a.val)
    (hp : Nat.Prime (10*a.val+b.val)) :
    10*a.val+b.val=11 ∨ 10*a.val+b.val=19 ∨
    10*a.val+b.val=37 ∨ 10*a.val+b.val=73 := by
  fin_cases a <;> fin_cases b <;> norm_num at ha h hp ⊢
theorem solution (n : ℕ) (hn : 10≤n) (hn' : n<100) :
    (n/10)^2+10*(n%10)=(n%10)^2+10*(n/10) ∧ Nat.Prime n ↔
    n=11 ∨ n=19 ∨ n=37 ∨ n=73 := by
  constructor
  · rintro ⟨h,hp⟩
    have hdecomp : 10*(n/10)+n%10=n := by omega
    have ha : 0<n/10 := by omega
    have he := checkDigit ⟨n/10,by omega⟩ ⟨n%10,by omega⟩ ha h (by simpa [hdecomp] using hp)
    change 10*(n/10)+n%10=11 ∨ 10*(n/10)+n%10=19 ∨
      10*(n/10)+n%10=37 ∨ 10*(n/10)+n%10=73 at he
    rwa [hdecomp] at he
  · rintro (rfl|rfl|rfl|rfl) <;> norm_num
#print axioms solution
end LeanMathProofs.Range0701_0750.N0710
