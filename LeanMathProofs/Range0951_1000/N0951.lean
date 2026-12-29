import Mathlib.Tactic
import Mathlib.Data.Nat.Digits
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly P19. -/
namespace LeanMathProofs.Range0951_1000.N0951
def digitSum (n : ℕ) := (Nat.digits 10 n).sum
theorem digit_step (n : ℕ) : digitSum n=n%10+digitSum (n/10) := by
  by_cases h : n=0
  · subst n; simp [digitSum]
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1<10) h, List.sum_cons]
theorem digit_short (n : ℕ) (hn:n<1000) :
    digitSum n=n%10+(n/10)%10+n/100 := by
  have hh : n/10/10=n/100 := by rw [Nat.div_div_eq_div_mul]
  have hlast : digitSum (n/100)=n/100 := by
    rw [digit_step]
    rw [Nat.div_eq_of_lt (show n/100<10 by omega),Nat.mod_eq_of_lt (show n/100<10 by omega)]
    simp [digitSum]
  rw [digit_step n,digit_step (n/10),hh,hlast]
  omega
def Fits (n : ℕ) : Prop := 0<n ∧ n % digitSum n=22
theorem witness : Fits 689 := by
  unfold Fits
  rw [digit_short 689 (by decide)]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem finite_check : ∀ i : Fin 689, ¬ (0 < i.val ∧ i.val % (i.val%10+(i.val/10)%10+i.val/100)=22) := by
  decide +kernel
theorem least : IsLeast {n : ℕ | Fits n} 689 := by
  refine ⟨witness,?_⟩
  intro n hn
  by_contra! h
  change Fits n at hn
  unfold Fits at hn
  rw [digit_short n (by omega)] at hn
  exact finite_check ⟨n,h⟩ hn
#print axioms digit_step
#print axioms digit_short
#print axioms witness
#print axioms finite_check
#print axioms least
end LeanMathProofs.Range0951_1000.N0951
