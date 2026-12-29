import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
namespace LeanMathProofs.Range1201_1250.N1239
/-! CMS COMC 1999 B2. Integral coefficients of monic cubic and
hypothetical integer linear and quadratic factors. Coefficients:
b=p+r, c=q+pr, d=qr. Odd bd+cd rules out this factorization. -/
theorem no_factor (b c d p q r : ℤ)
    (hb : b=p+r) (hc : c=q+p*r) (hd : d=q*r) : ¬ Odd (b*d+c*d) := by
  intro ⟨k,hk⟩
  subst b c d
  have hc := congrArg (fun i : ℤ => (i : ZMod 2)) hk
  push_cast at hc
  have hz : ∀ p q r : ZMod 2,
      (p+r)*(q*r)+(q+p*r)*(q*r)=0 := by decide
  rw [hz] at hc
  have htwo : (2:ZMod 2)=0 := by decide
  rw [htwo,zero_mul,zero_add] at hc
  exact zero_ne_one hc
/-- Functional form is stronger than a coefficient-level check: any
factorization as integer polynomials gives this identity at every x. -/
theorem no_polynomial_factor (b c d : ℤ) (hodd : Odd (b*d+c*d)) :
    ¬ ∃ p q r : ℤ, ∀ x : ℤ,
      x^3+b*x^2+c*x+d=(x+r)*(x^2+p*x+q) := by
  rintro ⟨p,q,r,h⟩
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  norm_num at h0 h1 hm
  have hd : d=q*r := by nlinarith only [h0]
  have hb : b=p+r := by nlinarith only [h0,h1,hm]
  have hc : c=q+p*r := by nlinarith only [h0,h1,hm]
  exact no_factor b c d p q r hb hc hd hodd
#print axioms no_polynomial_factor
#print axioms no_factor
end LeanMathProofs.Range1201_1250.N1239
