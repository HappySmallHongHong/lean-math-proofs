import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
/- Ni–Liu–Zhou, MIA28 (2025), Theorem 1 pp332–333,
   https://files.ele-math.com/articles/mia-28-22.pdf#page=6.
   Exact two-sided comparison of skew constant and James constant. -/
namespace LeanMathProofs.Range0951_1000.N0967
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def skewValues (a b:ℝ) :Set ℝ:={z|∃ x y:E,‖x‖=1∧‖y‖=1∧z=(‖a • x+b • y‖+‖b • x-a • y‖)/2}
def jamesValues :Set ℝ:={z|∃ x y:E,‖x‖=1∧‖y‖=1∧z=min ‖x+y‖ ‖x-y‖}
private theorem ncalc (a b:ℝ) (x y:E) (hx:‖x‖=1) (hy:‖y‖=1) :
    ‖a • x+a • y‖≤‖a • x+b • y‖+|a-b| ∧
    ‖a • x-a • y‖≤‖b • x-a • y‖+|a-b| ∧
    ‖b • x+b • y‖≤‖a • x+b • y‖+|a-b| ∧
    ‖b • x-b • y‖≤‖b • x-a • y‖+|a-b| := by
  have A:=norm_add_le (a • x+b • y) ((a-b) • y)
  have B:=norm_add_le (b • x-a • y) ((a-b) • x)
  have C:=norm_add_le (a • x+b • y) ((b-a) • x)
  have D:=norm_add_le (b • x-a • y) ((a-b) • y)
  rw [show a • x+b • y+(a-b) • y=a • x+a • y by module,norm_smul,Real.norm_eq_abs,hy,mul_one] at A
  rw [show b • x-a • y+(a-b) • x=a • x-a • y by module,norm_smul,Real.norm_eq_abs,hx,mul_one] at B
  rw [show a • x+b • y+(b-a) • x=b • x+b • y by module,norm_smul,Real.norm_eq_abs,hx,mul_one,abs_sub_comm b a] at C
  rw [show b • x-a • y+(a-b) • y=b • x-b • y by module,norm_smul,Real.norm_eq_abs,hy,mul_one] at D
  exact ⟨A,B,C,D⟩
private theorem upper (a b:ℝ) (x y:E) (hx:‖x‖=1) (hy:‖y‖=1) :
    (‖a • x+b • y‖+‖b • x-a • y‖)/2≤min ‖x+y‖ ‖x-y‖/2+1+|1-a|+|1-b| := by
  have A:=norm_add_le (x+y) ((a-1) • x+(b-1) • y)
  have B:=norm_add_le (x-y) ((b-1) • x+(1-a) • y)
  have C:=norm_add_le ((a-1) • x) ((b-1) • y)
  have D:=norm_add_le ((b-1) • x) ((1-a) • y)
  rw [show x+y+((a-1) • x+(b-1) • y)=a • x+b • y by module] at A
  rw [show x-y+((b-1) • x+(1-a) • y)=b • x-a • y by module] at B
  simp only [norm_smul,Real.norm_eq_abs,hx,hy,mul_one,abs_sub_comm a 1,abs_sub_comm b 1] at C D
  have U:=norm_add_le x y
  have V:=norm_sub_le x y
  rw [hx,hy] at U V
  rcases le_total ‖x+y‖ ‖x-y‖ with H|H
  · rw [min_eq_left H];linarith
  · rw [min_eq_right H];linarith
theorem solution (a b J A:ℝ) (ha:0<a) (hb:0<b)
    (hJ:IsLUB (jamesValues (E:=E)) J) (hA:IsLUB (skewValues (E:=E) a b) A) :
    max a b*J-|a-b|≤A ∧ A≤J/2+1+|1-a|+|1-b| := by
  have L (c:ℝ) (hc:0<c) (hca:c=a∨c=b) : c*J≤A+|a-b| := by
    have K: (A+|a-b|)/c ∈ upperBounds (jamesValues (E:=E)) := by
      rintro z ⟨x,y,hx,hy,rfl⟩
      have H:=ncalc a b x y hx hy
      have V:=hA.1 (show (‖a • x+b • y‖+‖b • x-a • y‖)/2∈skewValues (E:=E) a b from ⟨x,y,hx,hy,rfl⟩)
      have T:c*min ‖x+y‖ ‖x-y‖≤(‖a • x+b • y‖+‖b • x-a • y‖)/2+|a-b| := by
        rcases hca with rfl|rfl
        · simp only [←smul_add,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb] at H
          have X:=mul_le_mul_of_nonneg_left (min_le_left ‖x+y‖ ‖x-y‖) ha.le
          have Y:=mul_le_mul_of_nonneg_left (min_le_right ‖x+y‖ ‖x-y‖) ha.le
          linarith [H.1,H.2.1]
        · simp only [←smul_add,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb] at H
          have X:=mul_le_mul_of_nonneg_left (min_le_left ‖x+y‖ ‖x-y‖) hb.le
          have Y:=mul_le_mul_of_nonneg_left (min_le_right ‖x+y‖ ‖x-y‖) hb.le
          linarith [H.2.2.1,H.2.2.2]
      apply (le_div_iff₀ hc).mpr
      linarith
    have :=(le_div_iff₀ hc).mp (hJ.2 K)
    linarith
  constructor
  · rcases le_total a b with hab|hab
    · rw [max_eq_right hab]; linarith [L b hb (Or.inr rfl)]
    · rw [max_eq_left hab]; linarith [L a ha (Or.inl rfl)]
  · apply hA.2
    rintro z ⟨x,y,hx,hy,rfl⟩
    have H:=upper a b x y hx hy
    have V:=hJ.1 (show min ‖x+y‖ ‖x-y‖∈jamesValues (E:=E) from ⟨x,y,hx,hy,rfl⟩)
    linarith
#print axioms solution
end LeanMathProofs.Range0951_1000.N0967
