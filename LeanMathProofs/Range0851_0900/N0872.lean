import Mathlib.Tactic
/-! COMC 2015 C3, all subparts, p.7.
https://cms.math.ca/wp-content/uploads/2024/06/comc2015-official-solutions-en.pdf#page=7 -/
namespace LeanMathProofs.Range0851_0900.N0872
def Good (m n : ℤ) : Prop :=
  (m-n+1) ∣ (m^2+n^2+1) ∧ (m+n+1) ∣ (m^2+n^2+1)
theorem divisor_bound (m n : ℤ) (h : Good m n) : (m-n+1) ∣ 2*(n^2-n+1) := by
  have x : (m-n+1) ∣ (m-n+1)*(m+n-1) := dvd_mul_right _ _
  have y := dvd_sub h.1 x
  convert y using 1; ring
theorem part_a (m : ℤ) : Good m 3 ↔ m= -5 ∨ m=9 := by
  constructor
  · intro h
    have h1 := divisor_bound m 3 h
    norm_num at h1
    have h2 : (m+4) ∣ (26:ℤ) := by
      have hd : (m+4) ∣ m^2+10 := by convert h.2 using 1 <;> ring
      have x : (m+4) ∣ (m+4)*(m-4) := dvd_mul_right _ _
      convert dvd_sub hd x using 1; ring
    have e : (m-2).natAbs ∣ 14 := by
      rw [show m-2=m-3+1 by ring]
      exact Int.natAbs_dvd_natAbs.mpr h1
    have hh : (m-2).natAbs≤14 := Nat.le_of_dvd (by decide) e
    have hl : -12≤m := by omega
    have hu : m≤16 := by omega
    interval_cases m <;> norm_num at *
  · rintro (rfl|rfl) <;> unfold Good <;> decide
theorem part_b (n : ℤ) : ∃ m, Good m n := by
  refine ⟨n^2,⟨⟨n^2+n+1,by ring⟩,⟨n^2-n+1,by ring⟩⟩⟩
theorem part_c (n : ℤ) : Set.Finite {m : ℤ | Good m n} := by
  let B := 2*(n^2-n+1)
  have hb : 0<B := by dsimp [B]; nlinarith [sq_nonneg (2*n-1)]
  apply (Set.finite_Icc (a:=n-1-B) (b:=n-1+B)).subset
  intro m hm
  have hd : (m-n+1) ∣ B := divisor_bound m n hm
  have e := Int.natAbs_dvd_natAbs.mpr hd
  have hp : 0<B.natAbs := by omega
  have hle := Nat.le_of_dvd hp e
  change n-1-B≤m ∧ m≤n-1+B
  omega
#print axioms part_a
#print axioms part_b
#print axioms part_c
end LeanMathProofs.Range0851_0900.N0872
