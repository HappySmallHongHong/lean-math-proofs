import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Cast.Lemmas
namespace LeanMathProofs.Range0201_0250.N0204
private theorem sorted_cubes (x y z : ℤ) (hx : 0≤x) (hab : x<y) (hbc : y<z) :
    3*(x*y*z+x+y+z)≤x^3+y^3+z^3 ∧
    (3*(x*y*z+x+y+z)=x^3+y^3+z^3 ↔ y=x+1 ∧ z=y+1) := by
  have hy : 1≤y-x := by omega
  have hz : 1≤z-y := by omega
  have hsum : 0<x+y+z := by omega
  have h1 : 1≤(y-x)^2 := by nlinarith [mul_nonneg (show 0≤y-x-1 by omega) (show 0≤y-x+1 by omega)]
  have h2 : 1≤(z-y)^2 := by nlinarith [mul_nonneg (show 0≤z-y-1 by omega) (show 0≤z-y+1 by omega)]
  have h3 : 4≤(z-x)^2 := by nlinarith [mul_nonneg (show 0≤z-x-2 by omega) (show 0≤z-x+2 by omega)]
  have hsq : 6≤(x-y)^2+(y-z)^2+(z-x)^2 := by nlinarith
  have hid : 2*(x^3+y^3+z^3-3*(x*y*z+x+y+z)) =
      (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2-6) := by ring
  have hnon := mul_nonneg hsum.le (sub_nonneg.mpr hsq)
  constructor
  · nlinarith
  · constructor
    · intro he
      have hp : (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2-6)=0 := by linarith
      have hZero := (mul_eq_zero.mp hp).resolve_left (ne_of_gt hsum)
      have hu : y-x=1 := by
        by_contra! hh
        have hgt : 2≤y-x := by omega
        have h4 : 4≤(y-x)^2 := by nlinarith [mul_nonneg (show 0≤y-x-2 by omega) (show 0≤y-x+2 by omega)]
        nlinarith
      have hv : z-y=1 := by
        by_contra! hh
        have hgt : 2≤z-y := by omega
        have h4 : 4≤(z-y)^2 := by nlinarith [mul_nonneg (show 0≤z-y-2 by omega) (show 0≤z-y+2 by omega)]
        nlinarith
      omega
    · rintro ⟨rfl,rfl⟩
      ring
theorem austrian2021_final_p1 (a b c : ℤ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
    3*(a*b*c+a+b+c)≤a^3+b^3+c^3 ∧
    (3*(a*b*c+a+b+c)=a^3+b^3+c^3 ↔
      (b=a+1∧c=b+1)∨(c=a+1∧b=c+1)∨(a=b+1∧c=a+1)∨
      (c=b+1∧a=c+1)∨(a=c+1∧b=a+1)∨(b=c+1∧a=b+1)) := by
  have hs : (a<b∧b<c)∨(a<c∧c<b)∨(b<a∧a<c)∨(b<c∧c<a)∨(c<a∧a<b)∨(c<b∧b<a) := by omega
  have hequiv (u v w : ℤ) (hu : 0≤u) (huv : u<v) (hvw : v<w) := sorted_cubes u v w hu huv hvw
  constructor
  · rcases hs with h|h|h|h|h|h
    · exact (hequiv a b c ha h.1 h.2).1
    · have hh := (hequiv a c b ha h.1 h.2).1; nlinarith
    · have hh := (hequiv b a c hb h.1 h.2).1; nlinarith
    · have hh := (hequiv b c a hb h.1 h.2).1; nlinarith
    · have hh := (hequiv c a b hc h.1 h.2).1; nlinarith
    · have hh := (hequiv c b a hc h.1 h.2).1; nlinarith
  · constructor
    · intro he
      rcases hs with h|h|h|h|h|h
      · exact Or.inl ((hequiv a b c ha h.1 h.2).2.mp he)
      · exact Or.inr (Or.inl ((hequiv a c b ha h.1 h.2).2.mp (by nlinarith)))
      · exact Or.inr (Or.inr (Or.inl ((hequiv b a c hb h.1 h.2).2.mp (by nlinarith))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((hequiv b c a hb h.1 h.2).2.mp (by nlinarith)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hequiv c a b hc h.1 h.2).2.mp (by nlinarith))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hequiv c b a hc h.1 h.2).2.mp (by nlinarith))))))
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩) <;>
        rw [h2,h1] <;> ring
#print axioms austrian2021_final_p1
end LeanMathProofs.Range0201_0250.N0204
