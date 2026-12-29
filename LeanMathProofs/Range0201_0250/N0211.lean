import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
namespace LeanMathProofs.Range0201_0250.N0211
private theorem root_iff (p k : ℕ) (hk : 0<k) :
    p∣k^6-1 ↔ (k:ZMod p)^6=1 := by
  have hk1 : k^6-1+1=k^6 := Nat.sub_add_cancel (show 1≤k^6 from Nat.one_le_pow _ _ hk)
  have hcast : ((k^6-1:ℕ):ZMod p)+1=(k:ZMod p)^6 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] using congrArg (fun t : ℕ => (t:ZMod p)) hk1
  rw [←hcast]
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h; rw [h,zero_add]
  · intro h; exact add_right_cancel (show ((k^6-1:ℕ):ZMod p)+1=0+1 from by simpa using h)
theorem bmo2024_r1_q5 (p n : ℕ) (hp : p.Prime) (hn : 1<n)
    (hroot : p∣n^6-1) (hmin : ∀ k, 1<k → p∣k^6-1 → n≤k) :
    p∣(n+1)^6-1 ∨ p∣(n+2)^6-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p=2
  · subst p
    have hn3 : n≤3 := hmin 3 (by decide) (by decide)
    interval_cases n <;> norm_num at hroot ⊢
  have hpgt : 2<p := by have hh := hp.two_le; omega
  have hpm : ((p-1:ℕ):ZMod p)= -1 := by
    have hh : p-1+1=p := by omega
    have he : ((p-1:ℕ):ZMod p)+1=(p:ZMod p) := by simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun t : ℕ => (t:ZMod p)) hh
    simpa using eq_neg_of_add_eq_zero_left (by simpa using he)
  have hnle : n≤p-1 := hmin (p-1) (by omega) ((root_iff p _ (by omega)).mpr (by rw [hpm]; norm_num))
  let x : ZMod p := n
  have hx : x^6=1 := (root_iff p n (by omega)).mp hroot
  have hp0 : (x-1)*(x+1)*(x^2+x+1)*(x^2-x+1)=0 := by
    calc
      _ = x^6-1 := by ring
      _ = 0 := by rw [hx,sub_self]
  have hne : x≠1 := by
    intro hh
    have hc : ((n-1:ℕ):ZMod p)+1=x := by simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun t : ℕ => (t:ZMod p)) (show n-1+1=n by omega)
    rw [hh] at hc
    have hc0 : ((n-1:ℕ):ZMod p)=0 := add_right_cancel (show ((n-1:ℕ):ZMod p)+1=0+1 from by simpa using hc)
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hc0
    have hl := Nat.le_of_dvd (by omega : 0<n-1) hd
    omega
  rcases mul_eq_zero.mp hp0 with hp0|hp0
  · rcases mul_eq_zero.mp hp0 with hp0|hp0
    · rcases mul_eq_zero.mp hp0 with hp0|hp0
      · exact (hne (sub_eq_zero.mp hp0)).elim
      · right
        apply (root_iff p _ (by omega)).mpr
        have he : x+2=1 := by linear_combination hp0
        rw [Nat.cast_add]
        change (x+2)^6=1
        rw [he]
        norm_num
    · left
      apply (root_iff p _ (by omega)).mpr
      have he : x+1= -x^2 := by linear_combination hp0
      have he' : (x+1)^6=1 := by rw [he]; calc
        _ = (x^6)^2 := by ring
        _ = 1 := by rw [hx]; norm_num
      simpa [x,Nat.cast_add] using he'
  · have he : x-1=x^2 := by linear_combination -hp0
    have he' : (x-1)^6=1 := by rw [he,←pow_mul,show 2*6=6*2 by decide,pow_mul,hx]; norm_num
    have hn2 : n=2 := by
      by_contra! hn_ne
      have hn3 : 2<n := Nat.lt_of_le_of_ne (show 2≤n from hn) (Ne.symm hn_ne)
      have hc : ((n-1:ℕ):ZMod p)=x-1 := by
        have hh : n-1+1=n := by omega
        have hc : ((n-1:ℕ):ZMod p)+1=x := by simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun t : ℕ => (t:ZMod p)) hh
        exact eq_sub_of_add_eq hc
      have hlt : 1<n-1 := Nat.lt_sub_iff_add_lt.mpr hn3
      have hd := (root_iff p (n-1) (Nat.zero_lt_of_lt hlt)).mpr (by rw [hc]; exact he')
      have hh := hmin (n-1) hlt hd
      omega
    subst n
    have hz : (3:ZMod p)=0 := by norm_num [x] at hp0 ⊢; linear_combination hp0
    have hd : p∣3 := (ZMod.natCast_zmod_eq_zero_iff_dvd 3 p).mp (by simpa using hz)
    have hle := Nat.le_of_dvd (by decide : 0<3) hd
    have hval : p=3 := by omega
    subst p
    right; decide
#print axioms bmo2024_r1_q5
end LeanMathProofs.Range0201_0250.N0211
