import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LeanMathProofs.Range0001_0050.N0045
-- The fraction x/y lies strictly between p/q and r/s, with qr-ps=1.
-- The smallest possible denominator is q+s; its numerator is p+r.
theorem lower_and_unique (p q r s x y : ℤ)
    (hq : 0<q) (hs : 0<s) (hdet : q*r-p*s=1)
    (hl : p*y<q*x) (hu : s*x<r*y) :
    q+s ≤ y ∧ (y=q+s → x=p+r) := by
  have h1 : 1 ≤ q*x-p*y := by omega
  have h2 : 1 ≤ r*y-s*x := by omega
  have heq : s*(q*x-p*y)+q*(r*y-s*x)=y := by
    calc
      _ = y*(q*r-p*s) := by ring
      _ = y := by rw [hdet,mul_one]
  have hs1 := mul_nonneg (show 0 ≤ s by omega) (show 0 ≤ q*x-p*y-1 by omega)
  have hq2 := mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ r*y-s*x-1 by omega)
  constructor
  · nlinarith
  · intro hy
    have h3 : q*x-p*y = 1 := by
      by_contra hbad
      have hh : 0 < q*x-p*y-1 := by omega
      have hpos := mul_pos hs hh
      nlinarith
    have hh : q*(x-(p+r))=0 := by
      calc
        _ = (q*x-p*y)-(q*r-p*s)+p*(y-(q+s)) := by ring
        _ = 0 := by rw [h3,hdet,hy]; ring
    rcases mul_eq_zero.mp hh with h | h
    · omega
    · omega

theorem attained (p q r s : ℤ) (hdet : q*r-p*s=1) :
    p*(q+s)<q*(p+r) ∧ s*(p+r)<r*(q+s) := by constructor <;> nlinarith
end LeanMathProofs.Range0001_0050.N0045
#print axioms LeanMathProofs.Range0001_0050.N0045.lower_and_unique
#print axioms LeanMathProofs.Range0001_0050.N0045.attained
