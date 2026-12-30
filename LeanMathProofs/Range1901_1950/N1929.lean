import Mathlib
/-! Vetrik–Kaemawichanurat, DML15 (2025), Def1.1 and Lemma1.1 p24–25. Exact shifted product squared has strict coordinate increase and increasing shift differences. -/
namespace LeanMathProofs.Range1901_1950.N1929
def f (x y l : ℚ) := ((x+l)*(y+l))^2
def a (x c : ℚ) := (x+c)^2-x^2
theorem mono_inc (x z c : ℚ) (h : x≤z) (hc:0≤c) : a x c≤a z c := by unfold a; nlinarith [mul_nonneg (sub_nonneg.mpr h) hc]
theorem nonneg_inc (x c : ℚ) (hx:0≤x) (hc:0≤c) : 0≤a x c := by unfold a; nlinarith [mul_nonneg hx hc,sq_nonneg c]
theorem shift_formula (x y l c d : ℚ) : f (x+c) (y+d) l-f x y l = a (x+l) c*(y+l)^2 + a (y+l) d*(x+l)^2 + a (x+l) c*a (y+l) d := by unfold a f;ring
theorem propertyP (x1 x2 y1 y2 l c d : ℚ) (hx:1≤x1) (hy:1≤y1) (hl:-1<l) (hxx:x1≤x2) (hyy:y1≤y2) (hc:0≤c) (hd:0≤d) :
  f (x1+c) (y1+d) l-f x1 y1 l≤f (x2+c) (y2+d) l-f x2 y2 l := by
 rw [shift_formula,shift_formula]
 have hx1:0≤x1+l := by linarith
 have hy1:0≤y1+l := by linarith
 have hx2:0≤x2+l := by linarith
 have hy2:0≤y2+l := by linarith
 have ax := mono_inc (x1+l) (x2+l) c (by linarith) hc
 have ay := mono_inc (y1+l) (y2+l) d (by linarith) hd
 have sx : (x1+l)^2≤(x2+l)^2 := by nlinarith [mul_nonneg (by linarith : 0≤x2-x1) (by linarith : 0≤x2+x1+2*l)]
 have sy : (y1+l)^2≤(y2+l)^2 := by nlinarith [mul_nonneg (by linarith : 0≤y2-y1) (by linarith : 0≤y2+y1+2*l)]
 exact add_le_add (add_le_add (mul_le_mul ax sy (sq_nonneg _) (nonneg_inc _ _ hx2 hc)) (mul_le_mul ay sx (sq_nonneg _) (nonneg_inc _ _ hy2 hd))) (mul_le_mul ax ay (nonneg_inc _ _ hy1 hd) (nonneg_inc _ _ hx2 hc))
theorem strict_coord (x y z l : ℚ) (hx:1≤x) (hy:1≤y) (hl:-1<l) (h:x<z) : f x y l<f z y l := by
 unfold f
 have h1 : 0<(x+l)*(y+l) := mul_pos (by linarith) (by linarith)
 have h2 : (x+l)*(y+l)<(z+l)*(y+l) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
 nlinarith [mul_pos (sub_pos.mpr h2) (show 0<(x+l)*(y+l)+(z+l)*(y+l) by linarith)]
#print axioms LeanMathProofs.Range1901_1950.N1929.mono_inc
#print axioms LeanMathProofs.Range1901_1950.N1929.nonneg_inc
#print axioms LeanMathProofs.Range1901_1950.N1929.shift_formula
#print axioms LeanMathProofs.Range1901_1950.N1929.propertyP
#print axioms LeanMathProofs.Range1901_1950.N1929.strict_coord
end LeanMathProofs.Range1901_1950.N1929
