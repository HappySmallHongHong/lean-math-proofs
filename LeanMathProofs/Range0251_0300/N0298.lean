import Mathlib.Tactic
import Mathlib.Data.Finset.Prod

/-! CEMC Euclid 2025 Q8(b): count ordered distinct 4-digit palindromes
m>n with 35 dividing m-n. A 4-digit palindrome is a b b a,
with a in 1..9 and b in 0..9. The decimal-value encoding is checked below.
https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html
-/
namespace LeanMathProofs.Range0251_0300.N0298

def palindrome4 (m : ℕ) : Prop :=
  1001 ≤ m ∧ m ≤ 9999 ∧ m / 1000 = m % 10 ∧
  m / 100 % 10 = m / 10 % 10

def pal (a : Fin 9) (b : Fin 10) : ℕ := 1001*(a.val+1)+110*b.val

theorem digit_spec (m : ℕ) : palindrome4 m ↔
    ∃ a : Fin 9, ∃ b : Fin 10, m = pal a b := by
  constructor
  · rintro ⟨hlo,hhi,houter,hinner⟩
    have ha : m / 1000 - 1 < 9 := by omega
    have hb : m / 100 % 10 < 10 := by omega
    refine ⟨⟨m/1000-1,ha⟩,⟨m/100%10,hb⟩,?_⟩
    unfold pal
    simp only
    have h1 := Nat.div_add_mod m 10
    have h2 := Nat.div_add_mod (m/10) 10
    have h3 := Nat.div_add_mod (m/100) 10
    rw [Nat.div_div_eq_div_mul] at h2 h3
    norm_num at h2 h3
    omega
  · rintro ⟨a,b,rfl⟩
    have h : ∀ (a : Fin 9) (b : Fin 10), palindrome4 (pal a b) := by
      unfold palindrome4 pal
      decide +kernel
    exact h a b

def pals : Finset ℕ :=
  (Finset.univ : Finset (Fin 9 × Fin 10)).image (fun d=>pal d.1 d.2)

theorem mem_pals (m : ℕ) : m ∈ pals ↔ palindrome4 m := by
  rw [digit_spec]
  simp [pals]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,h.symm⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,h.symm⟩

def qualifying : Finset (ℕ × ℕ) :=
  (pals.product pals).filter (fun d => d.1 > d.2 ∧ (d.1-d.2) % 35 = 0)

theorem qualifying_spec (m n : ℕ) :
    (m,n) ∈ qualifying ↔ palindrome4 m ∧ palindrome4 n ∧
      m > n ∧ 35 ∣ m-n := by
  simp [qualifying, mem_pals, Nat.dvd_iff_mod_eq_zero, and_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem solution : qualifying.card = 91 := by decide +kernel

#print axioms digit_spec
#print axioms qualifying_spec
#print axioms solution
end LeanMathProofs.Range0251_0300.N0298
