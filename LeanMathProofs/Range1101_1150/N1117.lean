import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
/-! CMS COMC 2009 B4(a),(b), exam p.4; official solution pp.14–16.
https://cms.math.ca/wp-content/uploads/2024/06/comc2009-official-solutions-en.pdf#page=15
Actual triangular sums and the least positive index with a specified divisor.
Part (c) not claimed. -/
namespace LeanMathProofs.Range1101_1150.N1117
open Finset
open scoped BigOperators
def tri (s:ℕ) : ℕ := ∑ k∈range s,(k+1)
theorem tri_twice (s:ℕ) : 2*tri s=s*(s+1) := by
  induction s with
  | zero => simp [tri]
  | succ s ih =>
    unfold tri at *
    rw [sum_range_succ]
    nlinarith
def valid (n s:ℕ) : Prop := 0<s ∧ n∣tri s
instance (n s:ℕ) : Decidable (valid n s) := by unfold valid; infer_instance
theorem exists_valid (n:ℕ) (hn:0<n) : ∃ s,valid n s := by
  refine ⟨2*n,by omega,⟨2*n+1,?_⟩⟩
  have he:=tri_twice (2*n)
  nlinarith
noncomputable def f (n:ℕ) : ℕ := if h:0<n then Nat.find (exists_valid n h) else 0
theorem f_valid (n:ℕ) (hn:0<n) : valid n (f n) := by
  unfold f
  rw [dif_pos hn]
  exact Nat.find_spec (exists_valid n hn)
theorem f_le (n s:ℕ) (hn:0<n) (hs:valid n s) : f n≤s := by
  unfold f
  rw [dif_pos hn]
  exact Nat.find_min' (exists_valid n hn) hs
theorem f_eq_iff (n s:ℕ) (hn:0<n) :
    f n=s ↔ valid n s ∧ ∀ k∈Ico 1 s,¬n∣tri k := by
  constructor
  · intro h
    have hv:=f_valid n hn
    rw [h] at hv
    refine ⟨hv,?_⟩
    intro k hk hd
    have hmem:=mem_Ico.mp hk
    have hf:=f_le n k hn ⟨by omega,hd⟩
    omega
  · rintro ⟨hs,hmin⟩
    have hf:=f_valid n hn
    have hle:=f_le n s hn hs
    by_contra! hne
    exact hmin (f n) (mem_Ico.mpr ⟨by have hpos:=hf.1; omega,by omega⟩) hf.2
theorem part_a (n:ℕ) (hn:0<n) :
    f n=8 ↔ n=9 ∨ n=12 ∨ n=18 ∨ n=36 := by
  rw [f_eq_iff n 8 hn]
  have check (m:ℕ) (hm:m≤36) : (valid m 8 ∧ ∀ k∈Ico 1 8,¬m∣tri k) ↔
      m=9 ∨ m=12 ∨ m=18 ∨ m=36 := by
    interval_cases m <;> decide
  constructor
  · rintro ⟨h,hnone⟩
    have hd : n∣36 := by simpa [show tri 8=36 by decide] using h.2
    have hb:=Nat.le_of_dvd (by decide : 0<36) hd
    exact (check n hb).mp ⟨h,hnone⟩
  · rintro (rfl|rfl|rfl|rfl) <;> decide
theorem even_power_index (k:ℕ) : f (2^k)=2^(k+1)-1 := by
  have hp : 0<(2:ℕ)^k := by positivity
  have hspos : 0<2^(k+1)-1 := by rw [pow_succ]; omega
  have hs_eq : 2^(k+1)-1+1=2^(k+1) := by omega
  have hv : valid (2^k) (2^(k+1)-1) := by
    refine ⟨hspos,⟨2^(k+1)-1,?_⟩⟩
    have he:=tri_twice (2^(k+1)-1)
    rw [hs_eq] at he
    have hmul : (2^(k+1)-1)*2^(k+1)=2*(2^k*(2^(k+1)-1)) := by rw [pow_succ]; ring
    rw [hmul] at he
    omega
  have hmin (s:ℕ) (hv:valid (2^k) s) : 2^(k+1)-1≤s := by
    have hpos:=hv.1
    obtain ⟨j,hj⟩:=hv.2
    have hd : 2^(k+1)∣s*(s+1) := by
      refine ⟨j,?_⟩
      calc
        s*(s+1)=2*tri s := (tri_twice s).symm
        _=2*((2:ℕ)^k*j) := by rw [hj]
        _=2^(k+1)*j := by rw [pow_succ]; ring
    rcases Nat.even_or_odd s with hE|hO
    · have ho : Odd (s+1) := by obtain ⟨m,hm⟩:=hE; exact ⟨m,by omega⟩
      have hc : Nat.Coprime (2^(k+1)) (s+1) := (Nat.coprime_two_left.mpr ho).pow_left _
      have hh := Nat.le_of_dvd hpos (hc.dvd_of_dvd_mul_right hd)
      omega
    · have hc : Nat.Coprime (2^(k+1)) s := (Nat.coprime_two_left.mpr hO).pow_left _
      have hh := Nat.le_of_dvd (by omega : 0<s+1) (hc.dvd_of_dvd_mul_left hd)
      omega
  exact le_antisymm (f_le _ _ hp hv) (hmin _ (f_valid _ hp))
theorem odd_index_le (b:ℕ) (hb:1<b) (ho:Odd b) : f b≤b-1 := by
  obtain ⟨m,hm⟩:=ho
  apply f_le b (b-1) (by omega)
  refine ⟨by omega,⟨m,?_⟩⟩
  have he:=tri_twice (b-1)
  have he1:b-1=2*m := by omega
  have he2:b-1+1=b := by omega
  rw [he2] at he
  have hmul : (b-1)*b=2*(b*m) := by rw [he1]; ring
  rw [hmul] at he
  omega
theorem part_b : ∀ bound:ℕ,∃ b:ℕ,bound<b ∧ Odd b ∧ 2009<f (b+1)-f b := by
  intro bound
  let k:=bound+11
  have hk:11≤k := by dsimp [k]; omega
  have hp : 0<(2:ℕ)^k := by positivity
  have hlarge : 2048≤(2:ℕ)^k := by exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
  have hbound : bound+1<(2:ℕ)^k := by
    have h : k<2^k := Nat.lt_two_pow_self
    dsimp [k] at h ⊢
    omega
  let b:=2^k-1
  have hb:1<b := by dsimp [b]; omega
  have hbo:Odd b := by
    have he : k=k-1+1 := by omega
    refine ⟨2^(k-1)-1,?_⟩
    dsimp [b]
    nth_rw 1 [he]
    rw [pow_succ]
    have hpos : 0<(2:ℕ)^(k-1) := by positivity
    omega
  have he:b+1=2^k := by dsimp [b]; omega
  refine ⟨b,by dsimp [b]; omega,hbo,?_⟩
  rw [he,even_power_index]
  have hb' := odd_index_le b hb hbo
  dsimp [b] at hb' ⊢
  rw [pow_succ]
  omega
#print axioms tri_twice
#print axioms f_eq_iff
#print axioms part_a
#print axioms even_power_index
#print axioms part_b
end LeanMathProofs.Range1101_1150.N1117
