import Mathlib.Tactic
open scoped BigOperators
open Finset
/- Abramovich–Persson, MIA 16 (2013), Theorem 1 p.683;
   https://files.ele-math.com/articles/mia-16-51.pdf#page=5.
   Also Nikolova et al., JMI20 (2026), Remark 1 p1082.
   A superquadratic support for ψ induces a superterzatic support for xψ(x).
   At y=x the displayed inverse absolute difference is totalized as zero. -/
namespace LeanMathProofs.Range0801_0850.N0804
theorem solution (b:ℝ) (ψ C:ℝ→ℝ)
    (hs:∀ x y:ℝ,0≤x→x<b→0≤y→y<b→
      ψ y-ψ x-ψ |y-x|≥C x*(y-x)) :
    ∀ x y:ℝ,0≤x→x<b→0≤y→y<b→
      y*ψ y-x*ψ x≥C x*y*(y-x)+ψ x*(y-x)+y*|y-x|⁻¹*(|y-x| *ψ |y-x|) := by
  intro x y hx hxb hy hyb
  by_cases H:y=x
  · subst y; simp
  have E:|y-x|≠0 := abs_ne_zero.mpr (sub_ne_zero.mpr H)
  have A:=mul_le_mul_of_nonneg_left (hs x y hx hxb hy hyb) hy
  have B:y*|y-x|⁻¹*(|y-x| *ψ |y-x|)=y*ψ |y-x| := by field_simp;ring
  rw [B]
  nlinarith only [A]
/-- The finite superterzatic inequality (source Eq.2.4) for the same product. -/
theorem finite {ι:Type*} [Fintype ι] (b:ℝ) (ψ C:ℝ→ℝ)
    (hs:∀ x y:ℝ,0≤x→x<b→0≤y→y<b→
      ψ y-ψ x-ψ |y-x|≥C x*(y-x))
    (v w:ι→ℝ) (hv:∀ i,0≤v i) (hb:∀ i,v i<b)
    (hw:∀ i,0≤w i) (hws:∑ i,w i=1)
    (x:ℝ) (hx:0≤x) (hxb:x<b) (hmean:(∑ i,w i*v i)=x) :
    (∑ i,w i*(C x*v i*(v i-x)+v i*|v i-x|⁻¹*(|v i-x| *ψ |v i-x|))) ≤
    (∑ i,w i*(v i*ψ (v i)))-x*ψ x := by
  have H:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left
    (solution b ψ C hs x (v i) hx hxb (hv i) (hb i)) (hw i))
  have E:(∑ i,w i*(C x*v i*(v i-x)+ψ x*(v i-x)+v i*|v i-x|⁻¹*(|v i-x| *ψ |v i-x|)))=
      (∑ i,w i*(C x*v i*(v i-x)+v i*|v i-x|⁻¹*(|v i-x| *ψ |v i-x|)))+
      ψ x*((∑ i,w i*v i)-x*(∑ i,w i)) := by
    calc
      _=(∑ i,(w i*(C x*v i*(v i-x)+v i*|v i-x|⁻¹*(|v i-x| *ψ |v i-x|))+ψ x*(w i*v i-x*w i))) := by
        apply sum_congr rfl
        intro i _
        ring
      _=_ := by rw [sum_add_distrib,←mul_sum,sum_sub_distrib,←mul_sum]
  have F:(∑ i,w i*(v i*ψ (v i)-x*ψ x))=(∑ i,w i*(v i*ψ (v i)))-x*ψ x := by
    calc
      _=(∑ i,(w i*(v i*ψ (v i))-w i*(x*ψ x))) := by apply sum_congr rfl;intro i _;ring
      _=_ := by rw [sum_sub_distrib,←sum_mul,hws,one_mul]
  rw [E,F,hmean,hws,mul_one,sub_self,mul_zero,add_zero] at H
  exact H
#print axioms solution
#print axioms finite
end LeanMathProofs.Range0801_0850.N0804
