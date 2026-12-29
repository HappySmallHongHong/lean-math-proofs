import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
open scoped BigOperators
namespace LeanMathProofs.Range0251_0300.N0290
def product (a k : ℕ) := ∏ i ∈ Finset.range k, (a+i)
def digits (n : ℕ) : Prop := 470000≤n ∧ n<480000 ∧ n%100=74
private theorem prod4 (a : ℕ) : 4 ∣ product a 4 := by
  have h : ∃ i ∈ Finset.range 4, 4 ∣ a+i := by
    refine ⟨(4-a%4)%4,Finset.mem_range.mpr (by omega),?_⟩
    omega
  obtain ⟨i,hi,hdiv⟩ := h
  exact hdiv.trans (Finset.dvd_prod_of_mem (f := fun j => a+j) hi)
private theorem four_excluded (a k : ℕ) (hk : 4≤k) : 4∣product a k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => simpa using prod4 a
  | succ j ih =>
    unfold product at *
    rw [show 4+(j+1)=4+j+1 by omega,Finset.prod_range_succ]
    exact dvd_mul_of_dvd_left (ih (by omega)) _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem bounded_search : ∀ a : Fin 700, ∀ k : Fin 4, 0<a.val → 2≤k.val →
    digits (product a.val k.val) → a.val=77∧k.val=3 := by
  unfold digits
  decide +kernel
theorem unique (a k : ℕ) (ha : 0<a) (hk : 2≤k) (h : digits (product a k)) :
    a=77 ∧ k=3 := by
  have hk' : k<4 := by
    by_contra hn
    have h4 := four_excluded a k (by omega)
    unfold digits at h
    omega
  have ha' : a<700 := by
    have hp : a*(a+1) ≤ product a k := by
      have hk2 : k=2∨k=3 := by omega
      rcases hk2 with rfl|rfl
      · simp [product,Finset.prod_range_succ]
      · simp [product,Finset.prod_range_succ]
        exact Nat.le_mul_of_pos_right _ (by omega)
    unfold digits at h
    by_contra hn
    have h1 : 700*701 ≤ a*(a+1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact bounded_search ⟨a,ha'⟩ ⟨k,hk'⟩ ha hk h
theorem attained : digits (product 77 3) ∧ product 77 3=474474 := by unfold digits; decide
end LeanMathProofs.Range0251_0300.N0290
#print axioms LeanMathProofs.Range0251_0300.N0290.unique
#print axioms LeanMathProofs.Range0251_0300.N0290.attained
