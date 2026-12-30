import Mathlib
namespace LeanMathProofs.Range1701_1750.N1727
/- Ze Gu, JCMCC128 (2026), Theorem2.3 (p359), predecessor generator nonrepresentation. -/
def t (B C : ℤ) (i : ℕ) : ℤ := C * B ^ i - 1
theorem no_predecessors (B C : ℤ) (j : ℕ) (a : ℕ → ℕ)
    (hB : 2 ≤ B) (hC : B ^ j < C) (hj : 0 < j) :
    (∑ i ∈ Finset.range j, (a i : ℤ) * t B C i) ≠ t B C j := by
  intro he
  let S : ℤ := ∑ i ∈ Finset.range j, (a i : ℤ)
  let P : ℤ := ∑ i ∈ Finset.range j, (a i : ℤ) * B ^ i
  have hb : 1≤B := by omega
  have hpj : 1≤B^j := one_le_pow₀ hb
  have hc : 1<C := by omega
  have hc0 : 0≤C := by omega
  have hh : (∑ i ∈ Finset.range j, (a i : ℤ) * t B C i) = C*P-S := by
    dsimp [P,S,t]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hh,t] at he
  have hrel : C*(P-B^j)=S-1 := by linarith [he]
  have hs0 : 0≤S := by dsimp [S]; positivity
  have hs1 : 1≤S := by
    by_contra! h
    have hz : S=0 := by omega
    by_cases hq : 0≤P-B^j
    · have hprod := mul_nonneg hc0 hq
      omega
    · have hq' : P-B^j≤ -1 := by omega
      have hprod := mul_le_mul_of_nonneg_left hq' hc0
      omega
  have hsne : S≠1 := by
    intro hS
    have hzero : C*(P-B^j)=0 := by omega
    have hP : P=B^j := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by omega))
    have hle : P≤S*B^(j-1) := by
      dsimp [P,S]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ hb (by have := Finset.mem_range.mp hi; omega)
    have hlt : B^(j-1)<B^j := pow_lt_pow_right₀ (by omega : 1<B) (by omega)
    rw [hS,one_mul] at hle
    omega
  have hq : 1≤P-B^j := by
    by_contra! h
    have hm := mul_nonpos_of_nonneg_of_nonpos hc0 (by omega : P-B^j≤0)
    omega
  have hs : C+1≤S := by
    have hm := mul_le_mul_of_nonneg_left hq hc0
    rw [mul_one] at hm
    omega
  have hlow : (C-1)*S ≤ ∑ i ∈ Finset.range j, (a i : ℤ) * t B C i := by
    dsimp [S,t]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hp : 1≤B^i := one_le_pow₀ hb
    have h' : C-1≤ C*B^i-1 := by
      have hm := mul_le_mul_of_nonneg_left hp hc0
      rw [mul_one] at hm
      omega
    simpa [mul_comm] using mul_le_mul_of_nonneg_left h' (by positivity : 0≤(a i : ℤ))
  have hbound := mul_le_mul_of_nonneg_left hs (by omega : 0≤C-1)
  rw [hh] at hlow
  have hstrict := mul_lt_mul_of_pos_left hC (by omega : 0<C)
  nlinarith [he]
def sourceC (B:ℤ) (k n:ℕ) := (B-1)*B^(k+n)+B^n
theorem source_nonrepresentation (B:ℤ) (k n j:ℕ) (a:ℕ→ℕ)
    (hB:2≤B) (hj:0<j) (hj':j≤k+n) :
    (∑ i∈Finset.range j,(a i:ℤ)*t B (sourceC B k n) i) ≠ t B (sourceC B k n) j := by
  apply no_predecessors B (sourceC B k n) j a hB _ hj
  have hb:1≤B := by omega
  have hp : B^j≤B^(k+n) := pow_le_pow_right₀ hb hj'
  have hpow : 0≤B^(k+n) := pow_nonneg (by omega) _
  have hm := mul_le_mul_of_nonneg_right (show 1≤B-1 by omega) hpow
  have hn : 1≤B^n := one_le_pow₀ hb
  unfold sourceC
  rw [one_mul] at hm
  omega
theorem source_witness : sourceC 2 1 2=12 ∧ t 2 (sourceC 2 1 2) 3=95 := by norm_num [t,sourceC]
#print axioms source_nonrepresentation
#print axioms no_predecessors
#print axioms source_witness
end LeanMathProofs.Range1701_1750.N1727
