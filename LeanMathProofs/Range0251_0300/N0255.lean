import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Marghidanu (2025), Lacunary Nesbitt sums, Eq. (11).
https://www.ssmrmh.ro/wp-content/uploads/2025/08/INEQUALITIES-WITH-NESBITT-LACUNARY-SUMS.pdf -/
namespace LeanMathProofs.Range0251_0300.N0255
private theorem aux (u v : ℝ) (hu : 0<u) (hv : 0<v) (hv1 : v<1) :
    u/(u+v) < u^v := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁:=1-v) (w₂:=v) (p₁:=u) (p₂:=1)
      (by linarith) hv.le hu.le (by norm_num) (by ring)
  simp at h
  have hlt : u^(1-v) < u+v := by nlinarith [mul_pos hu hv]
  have he : u^(1-v)*u^v = u := by rw [← Real.rpow_add hu]; ring_nf; exact Real.rpow_one u
  apply (div_lt_iff₀ (by positivity : 0<u+v)).mpr
  calc
    u = u^(1-v)*u^v := he.symm
    _ < (u+v)*u^v := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hu _)
    _ = u^v*(u+v) := by ring
theorem solution (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : a<b+c) (hbc : b<c+a) (hca : c<a+b) :
    2 < (a/(b+c)+b/(c+a))^(c/(a+b))+
      (b/(c+a)+c/(a+b))^(a/(b+c))+(c/(a+b)+a/(b+c))^(b/(c+a)) := by
  let A := a/(b+c)
  let B := b/(c+a)
  let C := c/(a+b)
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hA' : A<1 := (div_lt_one (by positivity)).mpr hab
  have hB' : B<1 := (div_lt_one (by positivity)).mpr hbc
  have hC' : C<1 := (div_lt_one (by positivity)).mpr hca
  have h1 := aux (A+B) C (by positivity) hC hC'
  have h2 := aux (B+C) A (by positivity) hA hA'
  have h3 := aux (C+A) B (by positivity) hB hB'
  have he : (A+B)/(A+B+C)+(B+C)/(B+C+A)+(C+A)/(C+A+B)=2 := by
    rw [show B+C+A=A+B+C by ring,show C+A+B=A+B+C by ring]
    field_simp [ne_of_gt (show 0<A+B+C by positivity)]
    ring
  change 2 < (A+B)^C+(B+C)^A+(C+A)^B
  linarith
#print axioms solution
end LeanMathProofs.Range0251_0300.N0255
