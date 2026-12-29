import Mathlib.Tactic
namespace LeanMathProofs.Range1151_1200.N1188
def rev4 (n : ℕ) : ℕ :=
  1000*(n%10)+100*(n/10%10)+10*(n/100%10)+n/1000%10
def combined (u v : ℕ) : ℕ :=
  let p := 999*u+90*v
  p+rev4 p
/-- The gaps are u=d-a and v=c-b, so 0≤v≤u≤8. -/
theorem gaps (u v : ℕ) (hu : u ≤ 8) (hv : v ≤ u) :
    combined u v = 0 ∨ combined u v = 10890 ∨ combined u v = 10989 := by
  interval_cases u <;> interval_cases v <;> decide
def value (a b c d : ℕ) : ℕ :=
  let n := 1000*a+100*b+10*c+d
  let p := rev4 n-n
  p+rev4 p
theorem range_exact (a b c d : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hd : d ≤ 9) :
    value a b c d = 0 ∨ value a b c d = 10890 ∨ value a b c d = 10989 := by
  have he : rev4 (1000*a+100*b+10*c+d) = 1000*d+100*c+10*b+a := by
    unfold rev4
    omega
  simp only [value]
  rw [he]
  have h : 1000*d+100*c+10*b+a-(1000*a+100*b+10*c+d) = 999*(d-a)+90*(c-b) := by omega
  rw [h]
  exact gaps (d-a) (c-b) (by omega) (by omega)
theorem attain : value 1 1 1 1=0 ∧ value 1 1 1 2=10989 ∧ value 1 1 2 2=10890 := by decide
#print axioms range_exact
#print axioms attain
end LeanMathProofs.Range1151_1200.N1188
