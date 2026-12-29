import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0401_0450.N0445
def seq (k : ℤ) (n : ℕ) : ℤ :=
  if n%4=0 then k*n+1 else if n%4=1 then k-1 else if n%4=2 then k*(n+1)-1 else 1
theorem initial (k : ℤ) : seq k 0=1 := by simp [seq]
theorem recurrence (k : ℤ) (n : ℕ) :
    seq k (n+1)=k*(n+1)+(-1:ℤ)^(n+1)*seq k n := by
  have he : (-1:ℤ)^(n+1)=if (n+1)%2=0 then 1 else -1 := by
    simp [neg_one_pow_eq_ite,Nat.even_iff]
  rw [he]
  have hcases : n%4=0∨n%4=1∨n%4=2∨n%4=3 := by omega
  rcases hcases with h|h|h|h
  · have h1 : (n+1)%4=1 := by omega
    have h2 : (n+1)%2≠0 := by omega
    simp [seq,h,h1,h2,Nat.cast_add]; ring
  · have h1 : (n+1)%4=2 := by omega
    have h2 : (n+1)%2=0 := by omega
    simp [seq,h,h1,h2,Nat.cast_add]; ring
  · have h1 : (n+1)%4=3 := by omega
    have h2 : (n+1)%2≠0 := by omega
    simp [seq,h,h1,h2,Nat.cast_add]
  · have h1 : (n+1)%4=0 := by omega
    have h2 : (n+1)%2=0 := by omega
    simp [seq,h,h1,h2,Nat.cast_add]
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
private theorem divisors2001 (q : ℕ) (hmod : q%4=3) (hd : q∣2001) :
    q=3∨q=23∨q=87∨q=667 := by
  change q∣3*(23*29) at hd
  obtain ⟨a,b,ha,hb,he⟩:=Nat.dvd_mul.mp hd
  obtain ⟨c,d,hc,hd,hb⟩:=Nat.dvd_mul.mp hb
  have h1 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha
  have h2 := (Nat.dvd_prime (by decide : Nat.Prime 23)).mp hc
  have h3 := (Nat.dvd_prime (by decide : Nat.Prime 29)).mp hd
  rw [←he,←hb] at hmod ⊢
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;> norm_num at hmod ⊢
theorem solution (k : ℤ) (hk : 1<k) :
    (∃ n : ℕ, seq k n=2000) ↔ k=3∨k=23∨k=87∨k=667∨k=2001 := by
  constructor
  · rintro ⟨n,h⟩
    have hc : n%4=0∨n%4=1∨n%4=2∨n%4=3 := by omega
    rcases hc with hn|hn|hn|hn
    · simp [seq,hn] at h
      have he : 4∣(n:ℤ) := by exact_mod_cast (Nat.dvd_of_mod_eq_zero hn)
      obtain ⟨t,ht⟩:=he
      rw [ht] at h
      have hh : 4*(k*t)=1999 := by nlinarith only [h]
      omega
    · simp [seq,hn] at h; omega
    · simp [seq,hn] at h
      have hprod : k*((n:ℤ)+1)=2001 := by linarith
      have hm : (n+1)%4=3 := by omega
      have hd : (n+1)∣2001 := by
        exact_mod_cast (show ((n+1:ℕ):ℤ)∣(2001:ℤ) from ⟨k,by norm_num [Nat.cast_add]; nlinarith only [hprod]⟩)
      have hd' := divisors2001 (n+1) hm hd
      rcases hd' with hh|hh|hh|hh <;>
        (have hh' := congrArg (fun t : ℕ => (t:ℤ)) hh) <;> push_cast at hh' <;>
        rw [hh'] at hprod <;> omega
    · simp [seq,hn] at h
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨666,by decide⟩
    · exact ⟨86,by decide⟩
    · exact ⟨22,by decide⟩
    · exact ⟨2,by decide⟩
    · exact ⟨1,by decide⟩
#print axioms solution
end LeanMathProofs.Range0401_0450.N0445
