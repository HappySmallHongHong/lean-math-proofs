import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0151_0200.N0195
theorem swiss2019_n1 (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    a*b+2=a^3+2*b ↔ (a=1∧b=1)∨(a=3∧b=25)∨(a=4∧b=31)∨
       (a=5∧b=41)∨(a=8∧b=85) := by
  constructor
  · intro h
    by_cases hle : a≤2
    · interval_cases a <;> simp_all <;> omega
    · have ha2 : a-2+2=a := by omega
      have h1 : (a-2)*b+2=a^3 := by
        have hh := congrArg (fun x : ℕ => x*b) ha2
        dsimp only at hh
        nlinarith
      have h2 : (a-2)*(a^2+2*a+4)+8=a^3 := by
        have hh := congrArg (fun x : ℕ => x*(a^2+2*a+4)) ha2
        dsimp only at hh
        nlinarith
      have hd : a-2∣6 := by
        have hbnd : a^2+2*a+4≤b := by
          by_contra! hh
          have hp := Nat.mul_le_mul_left (a-2) (Nat.le_of_lt hh)
          omega
        have he : (a-2)*(b-(a^2+2*a+4))=6 := by
          rw [Nat.mul_sub_left_distrib]
          omega
        exact ⟨_,he.symm⟩
      have hbound : a≤8 := by have hh := Nat.le_of_dvd (by decide : 0<6) hd; omega
      interval_cases a <;> norm_num at h hd ⊢ <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
#print axioms swiss2019_n1
end LeanMathProofs.Range0151_0200.N0195
