import Mathlib.Data.Nat.Digits
import Mathlib.Tactic
namespace LeanMathProofs.Range0401_0450.N0447
def digitSumAux : ℕ→ℕ→ℕ
  | 0, _ => 0
  | k+1, n => n%10+digitSumAux k (n/10)
private theorem digitSum_eq (k n : ℕ) (hn : n<10^k) :
    digitSumAux k n=(Nat.digits 10 n).sum := by
  induction k generalizing n with
  | zero =>
    have h : n=0 := by norm_num at hn; omega
    simp [h,digitSumAux]
  | succ k ih =>
    by_cases hn0 : n=0
    · subst n
      simp only [digitSumAux,Nat.zero_mod,Nat.zero_div,Nat.digits_zero,List.sum_nil,zero_add]
      simpa using ih 0 (by positivity)
    · rw [digitSumAux,Nat.digits_def' (by decide : 1<10) (by omega : 0<n),List.sum_cons]
      have h : n/10<10^k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0<10)]
        simpa [pow_succ] using hn
      rw [ih _ h]
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
private theorem finiteCheck :
    ∀ n : Fin 100, 10≤n.val →
      (170∣digitSumAux n.val (10^n.val-n.val) ↔
        n.val=20∨n.val=39∨n.val=58∨n.val=77∨n.val=96) := by decide
theorem solution (n : ℕ) (hn : 10≤n) (hn' : n<100) :
    170∣(Nat.digits 10 (10^n-n)).sum ↔ n=20∨n=39∨n=58∨n=77∨n=96 := by
  have hpow : 0<10^n := by positivity
  have ht : 10^n-n<10^n := by omega
  rw [←digitSum_eq n (10^n-n) ht]
  exact finiteCheck ⟨n,hn'⟩ hn
#print axioms solution
end LeanMathProofs.Range0401_0450.N0447
