import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0691
theorem solution (s : ℕ) :
    (∃ a b : ℕ, a^2=b^2+35 ∧ s=a^2+b^2) ↔ s=37 ∨ s=613 := by
  constructor
  · rintro ⟨a,b,h,rfl⟩
    have hab : b<a := by
      by_contra! hle
      have hh := Nat.mul_le_mul hle hle
      nlinarith
    let u := a-b
    have hu : u+b=a := by dsimp [u]; omega
    have hf : u*(a+b)=35 := by nlinarith [congrArg (fun x : ℕ => x*(a+b)) hu]
    have hau : 0<u := by dsimp [u]; omega
    have hsum : 0<a+b := by omega
    have hbound : u≤35 := by
      have hh := Nat.mul_le_mul_left u (show 1≤a+b by omega)
      omega
    have hcases : (a=6 ∧ b=1) ∨ (a=18 ∧ b=17) := by
      interval_cases u <;> omega
    rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · rintro (rfl|rfl)
    · exact ⟨6,1,by decide,by decide⟩
    · exact ⟨18,17,by decide,by decide⟩
#print axioms solution
end LeanMathProofs.Range0651_0700.N0691
