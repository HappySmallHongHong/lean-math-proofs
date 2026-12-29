import Mathlib
namespace LeanMathProofs.Corrections.C0013
/-- One-based paper indices become m+1; the gap characterization in the
lemma's equation (1) makes both increments at most c+1. -/
theorem corrected_bounds (a b : ℕ → ℕ) (c : ℕ) (ha : a 0=0)
    (hb : 1≤b 0 ∧ b 0≤c) (sa : StrictMono a) (sb : StrictMono b)
    (ga : ∀ n, a (n+1) ≤ a n+c+1) (gb : ∀ n, b (n+1) ≤ b n+c+1)
    (m : ℕ) :
    a m ≤ (c+1)*m ∧ b m ≤ (c+1)*(m+1)-1 ∧
    -(c:ℤ)*m+1 ≤ (b m:ℤ)-(a m:ℤ) ∧
    (b m:ℤ)-(a m:ℤ) ≤ (c:ℤ)*(m+1) := by
  have h (n : ℕ) : n≤a n ∧ n+1≤b n ∧ a n≤(c+1)*n ∧ b n≤(c+1)*n+c := by
    induction n with
    | zero => simp [ha,hb]
    | succ n ih =>
      have hsa := sa (Nat.lt_succ_self n)
      have hsb := sb (Nat.lt_succ_self n)
      have hga := ga n
      have hgb := gb n
      simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at *
      omega
  have hh := h m
  have hb' : (c+1)*(m+1)-1 = (c+1)*m+c := by rw [Nat.mul_add,Nat.mul_one]; omega
  refine ⟨hh.2.2.1,by rw [hb']; exact hh.2.2.2,?_⟩
  have h1 : (m:ℤ)≤a m := by exact_mod_cast hh.1
  have h2 : (m:ℤ)+1≤b m := by exact_mod_cast hh.2.1
  have h3 : (a m:ℤ)≤((c:ℤ)+1)*m := by exact_mod_cast hh.2.2.1
  have h4 : (b m:ℤ)≤((c:ℤ)+1)*m+c := by exact_mod_cast hh.2.2.2
  constructor <;> linarith
/-- Explicit periodic word abbabb..., independent verification of the false printed bound. -/
def aPos (n : ℕ) := 3*n
def bPos (n : ℕ) := 3*(n/2)+(n%2)+1
theorem abb_occurrence_positions :
    StrictMono aPos ∧ StrictMono bPos ∧
    (∀ x, (∃ i, aPos i=x) ↔ x%3=0) ∧
    (∀ x, (∃ i, bPos i=x) ↔ x%3≠0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij; simp [aPos]; omega
  · intro i j hij; unfold bPos; omega
  · intro x; constructor
    · rintro ⟨i,rfl⟩; simp [aPos]
    · intro h; exact ⟨x/3, by unfold aPos; omega⟩
  · intro x; constructor
    · rintro ⟨i,rfl⟩; unfold bPos; omega
    · intro h
      refine ⟨2*(x/3)+(x%3)-1,?_⟩
      unfold bPos
      omega
theorem abb_max_gap :
    (∀ i, aPos (i+1)-aPos i=3 ∧ bPos (i+1)-bPos i ≤ 3) ∧ bPos 0=1 := by
  constructor
  · intro i; unfold aPos bPos; omega
  · decide
theorem printed_display_false :
    ¬ ((1-(2:ℤ))*4+1 ≤ (bPos 3:ℤ)-(aPos 3:ℤ)) := by decide
#print axioms corrected_bounds
#print axioms abb_occurrence_positions
#print axioms abb_max_gap
#print axioms printed_display_false
end LeanMathProofs.Corrections.C0013
