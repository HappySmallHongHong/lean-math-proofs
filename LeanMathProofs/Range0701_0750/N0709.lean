import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0709
open Finset
def Savage (n : ℕ) : Prop :=
  ∃ A B C : Finset ℕ, Disjoint A B ∧ Disjoint (A∪B) C ∧
    A∪B∪C=Icc 1 n ∧
    (∀ a∈A, a%2=1) ∧ (∀ b∈B, b%2=0) ∧
    (∀ c, 1≤c → c≤n → 3∣c → c∈C) ∧
    (∑ a∈A,a)=(∑ b∈B,b) ∧ (∑ b∈B,b)=(∑ c∈C,c)
lemma total (n : ℕ) : 2*(∑ i∈Icc 1 n,i)=n*(n+1) := by
  have h : Finset.range (n+1) = insert 0 (Icc 1 n) := by
    ext i
    simp
    omega
  have h0 : (0:ℕ)∉Icc 1 n := by simp
  have ht := Finset.sum_range_id_mul_two (n+1)
  rw [h,Finset.sum_insert h0,zero_add,Nat.add_sub_cancel] at ht
  simpa [Nat.mul_comm] using ht
lemma mult3_excluded (n : ℕ) (hn : 0<n) (h : Savage n) : ¬ 3∣n := by
  rintro ⟨m,hm⟩
  obtain ⟨A,B,C,hAB,hABC,hpart,_,_,hC,h1,h2⟩ := h
  have hsum : (∑ i∈Icc 1 n,i)=3*(∑ i∈C,i) := by
    rw [← hpart,Finset.sum_union hABC,Finset.sum_union hAB,h1,h2]
    omega
  let F := (Icc 1 m).image (fun i => 3*i)
  have hsub : F⊆C := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_Icc.mp hi
    exact hC (3*i) (by omega) (by omega) (dvd_mul_right _ _)
  have hle : (∑ i∈F,i)≤∑ i∈C,i := Finset.sum_le_sum_of_subset hsub
  have hf : (∑ i∈F,i)=3*(∑ i∈Icc 1 m,i) := by
    unfold F
    rw [Finset.sum_image (by intro a _ b _ h; omega),Finset.mul_sum]
  rw [hf] at hle
  have hnT := total n
  rw [hsum,hm] at hnT
  have hmT := total m
  nlinarith
theorem solution (n : ℕ) (hn : 0<n) (heven : n%2=0) (h : Savage n) :
    12∣n+4 := by
  have h3 := mult3_excluded n hn h
  obtain ⟨A,B,C,hAB,hABC,hpart,_,hB,_,h1,h2⟩ := h
  have hsum : (∑ i∈Icc 1 n,i)=3*(∑ i∈B,i) := by
    rw [← hpart,Finset.sum_union hABC,Finset.sum_union hAB,h1,← h2]
    omega
  have hB2 : 2∣∑ b∈B,b := Finset.dvd_sum (by intro b hb; have := hB b hb; omega)
  obtain ⟨k,hk⟩ := hB2
  have ht := total n
  rw [hsum,hk] at ht
  have h12 : (n*(n+1))%12=0 := by omega
  rw [Nat.mul_mod, Nat.add_mod] at h12
  have hmod : n%12=0 ∨ n%12=8 := by
    have he : n%12%2=0 := by omega
    have lo : n%12<12 := Nat.mod_lt _ (by decide)
    interval_cases hN : n%12 <;> norm_num at he h12 ⊢
  omega
#print axioms solution
end LeanMathProofs.Range0701_0750.N0709
