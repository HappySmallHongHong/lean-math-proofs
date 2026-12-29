import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023FermatContest.html
Q24. A convex quadrilateral has two opposite right angles. Cutting
across the common hypotenuse gives perpendicular legs (a,b) and (c,d);
the diagonal squares agree and twice areas add. All sides positive integers,
one equals 7. Prove the side-square sum and give an attainable configuration. -/
namespace LeanMathProofs.Range0451_0500.N0472
def cfg (a b c d : ℤ) : Prop :=
  0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
  a+b+c+d=224 ∧ a*b+c*d=4410 ∧ a^2+b^2=c^2+d^2 ∧
  (a=7 ∨ b=7 ∨ c=7 ∨ d=7)
theorem fixed_side (b c d : ℤ) (hp : 7+b+c+d=224)
    (ha : 7*b+c*d=4410) (hd : 7^2+b^2=c^2+d^2) :
    b=91 ∧ 7^2+b^2+c^2+d^2=16660 := by
  have hcs : c+d=217-b := by omega
  have hsq : (c+d)^2=(217-b)^2 := congrArg (fun x : ℤ => x^2) hcs
  have hb : b=91 := by nlinarith
  constructor
  · exact hb
  · rw [hb] at hd ⊢
    nlinarith
theorem side_square_sum (a b c d : ℤ) (h : cfg a b c d) :
    a^2+b^2+c^2+d^2=16660 := by
  obtain ⟨_,_,_,_,hp,ha,hd,h7⟩:=h
  rcases h7 with rfl|rfl|rfl|rfl
  · exact (fixed_side b c d hp ha hd).2
  · have h := (fixed_side a c d (by omega) (by nlinarith) (by nlinarith)).2
    nlinarith
  · have h := (fixed_side d a b (by omega) (by nlinarith) (by nlinarith)).2
    nlinarith
  · have h := (fixed_side c a b (by omega) (by nlinarith) (by nlinarith)).2
    nlinarith
theorem attainable : cfg 7 91 49 77 := by unfold cfg; decide
theorem requested_digits (a b c d : ℤ) (h : cfg a b c d) :
    (a^2+b^2+c^2+d^2)%100=60 := by
  rw [side_square_sum a b c d h]
  decide
#print axioms requested_digits
#print axioms fixed_side
#print axioms side_square_sum
#print axioms attainable
end LeanMathProofs.Range0451_0500.N0472
