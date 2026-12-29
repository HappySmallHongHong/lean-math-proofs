import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
namespace LeanMathProofs.Range0501_0550.N0512
def q (n : ℕ) := n/Nat.sqrt n
theorem solution (n : ℕ) (hn : 0<n) :
    q (n+1)<q n ↔ ∃ k : ℕ, 1<k ∧ n+1=k^2 := by
  let r:=Nat.sqrt n
  let s:=Nat.sqrt (n+1)
  have hr : r^2≤n := Nat.sqrt_le' _
  have hr' : n<(r+1)^2 := Nat.lt_succ_sqrt' _
  have hs : s^2≤n+1 := Nat.sqrt_le' _
  have hs' : n+1<(s+1)^2 := Nat.lt_succ_sqrt' _
  have hrpos : 0<r := by
    by_contra hh
    have he : r=0 := by omega
    rw [he] at hr'
    norm_num at hr'
    omega
  have hrs : r≤s := Nat.sqrt_le_sqrt (by omega)
  have hsr : s≤r+1 := by
    by_contra hh
    have hpow := Nat.pow_le_pow_left (show r+2≤s by omega) 2
    nlinarith
  constructor
  · intro h
    have hsne : s≠r := by
      intro he
      have hmono : n/r≤(n+1)/r := Nat.div_le_div_right (by omega)
      change (n+1)/s<n/r at h
      rw [he] at h
      omega
    have hseq : s=r+1 := by omega
    refine ⟨s,by omega,?_⟩
    rw [hseq] at hs ⊢
    omega
  · rintro ⟨k,hk,hk'⟩
    have hsk : s=k := by
      change Nat.sqrt (n+1)=k
      rw [hk']
      symm
      exact Nat.eq_sqrt'.mpr ⟨le_rfl,by nlinarith⟩
    have hrk : r+1=k := by
      have he : r<k := by
        change Nat.sqrt n<k
        exact Nat.sqrt_lt'.2 (by omega)
      omega
    have hn' : n=r*(r+2) := by
      have hh : n+1=(r+1)^2 := by rw [hrk]; exact hk'
      nlinarith only [hh]
    have hq1 : q n=r+2 := by
      change n/r=r+2
      exact Nat.div_eq_of_eq_mul_right hrpos hn'
    have hq2 : q (n+1)=k := by
      change (n+1)/s=k
      rw [hsk,hk',pow_two]
      exact Nat.mul_div_cancel _ (by omega)
    rw [hq1,hq2]; omega
#print axioms solution
end LeanMathProofs.Range0501_0550.N0512
