import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0251_0300.N0270
def ramp (N : ℕ) : Prop := ∃ a b c : ℕ, 0<a ∧ a<b ∧ b<c ∧ a∣b ∧ b∣c ∧ a+b+c=N
theorem solution (p n : ℕ) (hp : p.Prime) (hn : 0<n) :
    ramp (p^n) ↔ 7≤p^n ∧ p^n≠8 := by
  constructor
  · rintro ⟨a,b,c,ha,hab,hbc,⟨k,hk⟩,⟨l,hl⟩,hs⟩
    have hk2 : 2≤k := by
      by_contra! h; interval_cases k <;> simp_all
    have hl2 : 2≤l := by
      by_contra! h; interval_cases l <;> simp_all
    have hb2 : 2*a≤b := by rw [hk]; simpa [Nat.mul_comm] using Nat.mul_le_mul_left a hk2
    have hc2 : 2*b≤c := by rw [hl]; simpa [Nat.mul_comm] using Nat.mul_le_mul_left b hl2
    constructor
    · omega
    · intro h8
      have ha1 : a=1 := by omega
      have hb2' : b=2 := by omega
      have hc5 : c=5 := by omega
      rw [hb2',hc5] at hl
      omega
  · rintro ⟨h7,h8⟩
    by_cases h2 : p=2
    · subst p
      have hn4 : 4≤n := by
        by_contra hn'
        have hn3 : n≤3 := by omega
        interval_cases n <;> norm_num at *
      let a := 2^(n-4)
      have ha : 0<a := by positivity
      have hpow : 2^n=16*a := by
        have he : n=4+(n-4) := by omega
        conv_lhs => rw [he,pow_add]
        norm_num [a]
      exact ⟨a,3*a,12*a,ha,by omega,by omega,⟨3,by ring⟩,⟨4,by ring⟩,by omega⟩
    · have hpodd : p%2=1 := by
        rcases hp.eq_two_or_odd with h|h
        · contradiction
        · omega
      have hodd : p^n%2=1 := by
        rw [Nat.pow_mod,hpodd]; simp
      let k := (p^n-3)/2
      have hk : 2≤k := by dsimp [k]; omega
      refine ⟨1,2,2*k,by decide,by decide,by omega,one_dvd _,⟨k,rfl⟩,?_⟩
      dsimp [k]
      omega
#print axioms solution
end LeanMathProofs.Range0251_0300.N0270
