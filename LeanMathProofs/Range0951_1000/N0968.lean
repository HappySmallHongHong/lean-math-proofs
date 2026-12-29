import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic
/- Ni–Liu–Zhou, MIA28 (2025), Proposition 4 p336,
   https://files.ele-math.com/articles/mia-28-22.pdf#page=10.
   Ratio comparison of skew and ordinary A2 constants. -/
namespace LeanMathProofs.Range0951_1000.N0968
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def values (a b:ℝ) :Set ℝ:={z|∃ x y:E,‖x‖=1∧‖y‖=1∧z=(‖a • x+b • y‖+‖b • x-a • y‖)/2}
private theorem ordered (a b:ℝ) (ha:0<a) (hb:a≤b) (x y:E) (hx:‖x‖=1) (hy:‖y‖=1) :
    a*((‖x+y‖+‖x-y‖)/2)≤(‖a • x+b • y‖+‖b • x-a • y‖)/2 ∧
    (‖a • x+b • y‖+‖b • x-a • y‖)/2≤b*((‖x+y‖+‖x-y‖)/2) := by
  have hb0:0<b:=ha.trans_le hb
  let t:=a/b
  have ht:0≤t:=div_nonneg ha.le hb0.le
  have ht':t≤1:=(div_le_one hb0).mpr hb
  have ht0:0<t:=div_pos ha hb0
  have B: t*b=a:=div_mul_cancel₀ _ hb0.ne'
  have N:2≤‖x+y‖+‖x-y‖:=by
    have H:=norm_add_le (x+y) (x-y)
    rw [show x+y+(x-y)=(2:ℝ) • x by module,norm_smul,Real.norm_eq_abs,hx,mul_one,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at H
    exact H
  have conv (u v:E) (s:ℝ) (hs:0≤s) (hs':s≤1) :
      ‖s • u+(1-s) • v‖≤s*‖u‖+(1-s)*‖v‖:=by
    have H:=norm_add_le (s • u) ((1-s) • v)
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg (sub_nonneg.mpr hs')] using H
  have E1:a • x+b • y=b • (t • x+y):=by rw [smul_add,smul_smul,mul_comm b t,B]
  have E2:b • x-a • y=b • (x-t • y):=by rw [smul_sub,smul_smul,mul_comm b t,B]
  have R1:=conv (x+y) y t ht ht'
  rw [show t • (x+y)+(1-t) • y=t • x+y by module,hy] at R1
  have R2:=conv (x-y) x t ht ht'
  rw [show t • (x-y)+(1-t) • x=x-t • y by module,hx] at R2
  have R:=add_le_add R1 R2
  have U:‖t • x+y‖+‖x-t • y‖≤‖x+y‖+‖x-y‖:=by
    nlinarith only [R,mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr N)]
  have A1:x+y=t • (x+(b/a) • y)+(1-t) • x:=by
    rw [smul_add,smul_smul]
    have T:t*(b/a)=1:=by dsimp [t];field_simp [ha.ne',hb0.ne']
    rw [T,one_smul];module
  have A2:x-y=t • ((b/a) • x-y)+(1-t) • (-y):=by
    rw [smul_sub,smul_smul]
    have T:t*(b/a)=1:=by dsimp [t];field_simp [ha.ne',hb0.ne']
    rw [T,one_smul];module
  have L1:=conv (x+(b/a) • y) x t ht ht'
  have L2:=conv ((b/a) • x-y) (-y) t ht ht'
  rw [←A1,hx] at L1
  rw [←A2,norm_neg,hy] at L2
  have L:=add_le_add L1 L2
  have L':‖x+y‖+‖x-y‖≤‖x+(b/a) • y‖+‖(b/a) • x-y‖:=by
    have H:‖x+y‖+‖x-y‖≤t*(‖x+(b/a) • y‖+‖(b/a) • x-y‖)+(1-t)*(‖x+y‖+‖x-y‖):=by
      nlinarith only [L,mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr N)]
    exact le_of_mul_le_mul_left (by nlinarith only [H] : t*(‖x+y‖+‖x-y‖)≤t*(‖x+(b/a) • y‖+‖(b/a) • x-y‖)) ht0
  have F1:a • x+b • y=a • (x+(b/a) • y):=by rw [smul_add,smul_smul];congr 2;field_simp
  have F2:b • x-a • y=a • ((b/a) • x-y):=by rw [smul_sub,smul_smul];congr 2;field_simp
  constructor
  · rw [F1,F2,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    nlinarith only [mul_le_mul_of_nonneg_left L' ha.le]
  · rw [E1,E2,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hb0]
    nlinarith only [mul_le_mul_of_nonneg_left U hb0.le]
theorem solution (a b A A2:ℝ) (ha:0<a) (hb:0<b)
    (hA:IsLUB (values (E:=E) a b) A) (h2:IsLUB (values (E:=E) 1 1) A2) :
    min a b*A2≤A ∧ A≤max a b*A2 := by
  have H (x y:E) (hx:‖x‖=1) (hy:‖y‖=1):
      min a b*((‖x+y‖+‖x-y‖)/2)≤(‖a • x+b • y‖+‖b • x-a • y‖)/2 ∧
      (‖a • x+b • y‖+‖b • x-a • y‖)/2≤max a b*((‖x+y‖+‖x-y‖)/2) := by
    rcases le_total a b with hab|hab
    · simpa [min_eq_left hab,max_eq_right hab] using ordered a b ha hab x y hx hy
    · have P:=ordered b a hb hab y x hy hx
      simpa [min_eq_right hab,max_eq_left hab,add_comm, norm_sub_rev] using P
  have hp:0<min a b:=lt_min ha hb
  have hq:0≤max a b:=ha.le.trans (le_max_left _ _)
  constructor
  · have K:A/min a b∈upperBounds (values (E:=E) 1 1):=by
      rintro z ⟨x,y,hx,hy,rfl⟩
      simp only [one_smul]
      apply (le_div_iff₀ hp).mpr
      have P:=hA.1 (show (‖a • x+b • y‖+‖b • x-a • y‖)/2∈values (E:=E) a b from ⟨x,y,hx,hy,rfl⟩)
      linarith [(H x y hx hy).1]
    have :=(le_div_iff₀ hp).mp (h2.2 K)
    linarith
  · apply hA.2
    rintro z ⟨x,y,hx,hy,rfl⟩
    have P:=h2.1 (show (‖(1:ℝ) • x+(1:ℝ) • y‖+‖(1:ℝ) • x-(1:ℝ) • y‖)/2∈values (E:=E) 1 1 from ⟨x,y,hx,hy,rfl⟩)
    simp only [one_smul] at P
    exact (H x y hx hy).2.trans (mul_le_mul_of_nonneg_left P hq)
#print axioms solution
end LeanMathProofs.Range0951_1000.N0968
