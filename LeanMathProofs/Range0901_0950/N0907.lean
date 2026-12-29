import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
/- Marinescu–Monea–Opincariu–Stroe, JMI 7 (2013) 151–159,
   Thm3.1 p153, https://files.ele-math.com/articles/jmi-07-14.pdf#page=3.
   Positive-homogeneity makes subadditivity equivalent to convexity of
   a normalized coordinate section (fixed coordinate k; implies existential). -/
namespace LeanMathProofs.Range0901_0950.N0907
open Set
def Pos {ι:Type*} (x:ι→ℝ):Prop := ∀ i,0<x i
theorem solution {ι:Type*} (f:(ι→ℝ)→ℝ)
    (hom:∀ (t:ℝ) (x:ι→ℝ), 0<t→Pos x→f (t • x)=t*f x)
    (k:ι) :
    (∀ x y,Pos x→Pos y→f (x+y)≤f x+f y) ↔ ConvexOn ℝ {x:ι→ℝ|Pos x ∧ x k=1} f := by
  constructor
  · intro h
    constructor
    · intro x hx y hy a b ha hb hab
      have hx':Pos x:=hx.1
      have hy':Pos y:=hy.1
      refine ⟨?_,?_⟩
      · intro i
        change 0<a*x i+b*y i
        rcases eq_or_lt_of_le ha with ha0|ha0
        · have hb':0<b:=by linarith
          simpa [←ha0] using mul_pos hb' (hy' i)
        · exact add_pos_of_pos_of_nonneg (mul_pos ha0 (hx' i)) (mul_nonneg hb (hy' i).le)
      · change a*x k+b*y k=1
        rw [hx.2,hy.2,mul_one,mul_one,hab]
    · intro x hx y hy a b ha hb hab
      rcases eq_or_lt_of_le ha with ha0|ha0
      · have hb':b=1:=by linarith
        simp [←ha0,hb']
      rcases eq_or_lt_of_le hb with hb0|hb0
      · have ha':a=1:=by linarith
        simp [←hb0,ha']
      have X:Pos (a • x):=fun i=>mul_pos ha0 (hx.1 i)
      have Y:Pos (b • y):=fun i=>mul_pos hb0 (hy.1 i)
      rw [smul_eq_mul,smul_eq_mul,←hom a x ha0 hx.1,←hom b y hb0 hy.1]
      exact h _ _ X Y
  · intro h x y hx hy
    let q:=x k+y k
    have hq:0<q:=add_pos (hx k) (hy k)
    let u:ι→ℝ := (x k)⁻¹ • x
    let v:ι→ℝ := (y k)⁻¹ • y
    have hu:Pos u:=fun i=>mul_pos (inv_pos.mpr (hx k)) (hx i)
    have hv:Pos v:=fun i=>mul_pos (inv_pos.mpr (hy k)) (hy i)
    have hu1:u k=1:=inv_mul_cancel₀ (hx k).ne'
    have hv1:v k=1:=inv_mul_cancel₀ (hy k).ne'
    let a:=x k/q
    let b:=y k/q
    have ha:0<a:=div_pos (hx k) hq
    have hb:0<b:=div_pos (hy k) hq
    have hab:a+b=1:=by dsimp [a,b]; rw [←add_div]; exact div_self hq.ne'
    have J:=h.2 (show u∈{x:ι→ℝ|Pos x∧x k=1} from ⟨hu,hu1⟩) (show v∈{x:ι→ℝ|Pos x∧x k=1} from ⟨hv,hv1⟩) ha.le hb.le hab
    have E:a • u+b • v=q⁻¹ • (x+y):=by
      funext i
      change a*((x k)⁻¹*x i)+b*((y k)⁻¹*y i)=q⁻¹*(x i+y i)
      dsimp [a,b]; field_simp [(hx k).ne',(hy k).ne',hq.ne']; ring
    have hxy:Pos (x+y):=fun i=>add_pos (hx i) (hy i)
    rw [E,hom _ (x+y) (inv_pos.mpr hq) hxy] at J
    dsimp [u,v] at J
    rw [hom _ x (inv_pos.mpr (hx k)) hx,hom _ y (inv_pos.mpr (hy k)) hy] at J
    dsimp [a,b] at J
    have K:=mul_le_mul_of_nonneg_left J hq.le
    have A:q*(q⁻¹*f (x+y))=f (x+y):=by field_simp
    have B:q*(x k/q*((x k)⁻¹*f x)+y k/q*((y k)⁻¹*f y))=f x+f y:=by field_simp [hq.ne',(hx k).ne',(hy k).ne']; ring
    rw [A,B] at K
    exact K
#print axioms solution
end LeanMathProofs.Range0901_0950.N0907
