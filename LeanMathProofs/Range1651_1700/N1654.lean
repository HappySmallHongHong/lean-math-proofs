import Mathlib

/- CMS CLMC2025 C2. Positive n with n+45 dividing n²: exactly seven via divisors of 2025.
   Exact equivalence, universal finite-set membership and cardinality. Official solution Q12. -/

namespace LeanMathProofs.Range1651_1700.N1654
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem divisor_equiv (n : ℕ) : n+45 ∣ n^2 ↔ n+45 ∣ 2025 := by
  have h : (n+45)*(n+45)=n^2+90*n+2025 := by ring
  have h' : (n+45)*90=90*n+4050 := by ring
  constructor
  · intro hd
    have H : n+45 ∣ n^2+90*n+2025 := h ▸ dvd_mul_right _ _
    have H2 : n+45 ∣ 90*n+4050 := h' ▸ dvd_mul_right _ _
    have H3 := Nat.dvd_sub (Nat.dvd_add hd H2) H
    have he : (n^2+(90*n+4050))-(n^2+90*n+2025)=2025 := by omega
    rw [he] at H3
    exact H3
  · intro hd
    have H : n+45 ∣ n^2+90*n+2025 := h ▸ dvd_mul_right _ _
    have H2 : n+45 ∣ 90*n+4050 := h' ▸ dvd_mul_right _ _
    have H3 := Nat.dvd_sub (Nat.dvd_add H hd) H2
    have he : (n^2+90*n+2025+2025)-(90*n+4050)=n^2 := by omega
    rw [he] at H3
    exact H3
theorem bound (n : ℕ) (h : n+45 ∣ n^2) : n≤1980 := by
  have H := Nat.le_of_dvd (by decide : 0<2025) ((divisor_equiv n).mp h)
  omega
def solutions : Finset ℕ := ((Nat.divisors 2025).filter (fun d => 45<d)).image (fun d => d-45)
theorem solution_mem (n : ℕ) : n ∈ solutions ↔ 0<n ∧ n+45 ∣ n^2 := by
  simp only [solutions,Finset.mem_image,Finset.mem_filter,Nat.mem_divisors]
  constructor
  · rintro ⟨d, ⟨⟨hd,_⟩,hgt⟩,rfl⟩
    constructor
    · omega
    · apply (divisor_equiv _).mpr
      rw [Nat.sub_add_cancel (by omega : 45≤d)]
      exact hd
  · rintro ⟨hn,hd⟩
    exact ⟨n+45,⟨⟨(divisor_equiv n).mp hd,by decide⟩,by omega⟩,by omega⟩
theorem exact_count : solutions.card=7 := by decide
theorem count : ((Nat.divisors 2025).filter (fun d => 45<d)).card=7 := by decide

#print axioms divisor_equiv
#print axioms bound
#print axioms solution_mem
#print axioms exact_count
#print axioms count
end LeanMathProofs.Range1651_1700.N1654
