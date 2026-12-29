import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic
/- Adamek, MIA 22 (2019) 1355–1364, Thm2 p1359 (Thm1 support),
   https://files.ele-math.com/articles/mia-22-93.pdf#page=5.
   Jensen with symmetric, zero-normalized arbitrary F-error. -/
namespace LeanMathProofs.Range0851_0900.N0864
open Set Filter
open scoped Topology BigOperators
noncomputable def Fhat (F:ℝ→ℝ) (x:ℝ):ℝ := if x=0 then 0 else max (F x) (F (-x))
def FC (I:Set ℝ) (f F:ℝ→ℝ) :=
  ∀ x∈I, ∀ y∈I, ∀ t:ℝ, 0<t→t<1→
      f (t*x+(1-t)*y) ≤ t*f x+(1-t)*f y-t*(1-t)*F (x-y)
theorem support {I:Set ℝ} (hI:IsOpen I) (f F:ℝ→ℝ) (h:FC I f F)
    (hd:DifferentiableOn ℝ f I) {x y:ℝ} (hx:x∈I) (hy:y∈I) :
    f x+deriv f x*(y-x)+Fhat F (y-x) ≤ f y := by
  by_cases hxy:y=x
  · simp [hxy,Fhat]
  have hder:HasDerivAt f (deriv f x) x:=((hd x hx).differentiableAt (hI.mem_nhds hx)).hasDerivAt
  let g (t:ℝ):=f (x+t*(y-x))
  have hg:HasDerivAt g (deriv f x*(y-x)) 0:=by
    have A:HasDerivAt (fun t:ℝ=>x+t*(y-x)) (y-x) 0:=by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (y-x)).const_add x
    have hder':HasDerivAt f (deriv f x) (x+0*(y-x)):=by simpa using hder
    have H:=hder'.comp 0 (show HasDerivAt (fun t:ℝ=>x+t*(y-x)) (y-x) 0 from A)
    simpa [g] using H
  have L:=hg.tendsto_slope_zero_right
  simp only [zero_add,smul_eq_mul] at L
  have R: Tendsto (fun t:ℝ=>f y-f x-(1-t)*Fhat F (y-x)) (𝓝[>] 0) (𝓝 (f y-f x-Fhat F (y-x))) := by
    have C:Continuous (fun t:ℝ=>f y-f x-(1-t)*Fhat F (y-x)):=by fun_prop
    have Z:=C.continuousAt (x:=(0:ℝ))
    have Z':=Z.continuousWithinAt (s:=Ioi (0:ℝ))
    simpa [ContinuousWithinAt] using Z'
  have E:∀ᶠ t:ℝ in 𝓝[>] 0, t⁻¹*(g t-g 0)≤f y-f x-(1-t)*Fhat F (y-x):=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    have A:=h y hy x hx t ht.1 ht.2
    have B:=h x hx y hy (1-t) (by linarith [ht.2]) (by linarith [ht.1])
    have W:x+t*(y-x)=t*y+(1-t)*x:=by ring
    have Z:x+t*(y-x)=(1-t)*x+(1-(1-t))*y:=by ring
    rw [←W] at A
    rw [←Z,show x-y=-(y-x) by ring] at B
    have T:0≤t*(1-t):=mul_nonneg ht.1.le (by linarith [ht.2])
    have N:g t≤t*f y+(1-t)*f x-t*(1-t)*Fhat F (y-x):=by
      dsimp [g,Fhat]
      rw [if_neg (sub_ne_zero.mpr hxy)]
      rcases le_total (F (y-x)) (F (-(y-x))) with H|H
      · rw [max_eq_right H]; nlinarith only [B]
      · rw [max_eq_left H]; exact A
    have G:g 0=f x:=by simp [g]
    rw [G,←div_eq_inv_mul]
    apply (div_le_iff₀ ht.1).mpr
    nlinarith only [N]
  have H:=le_of_tendsto_of_tendsto L R E
  linarith
theorem solution {ι:Type*} (s:Finset ι) (I:Set ℝ) (hI:IsOpen I) (hC:Convex ℝ I)
    (f F:ℝ→ℝ) (h:FC I f F) (hd:DifferentiableOn ℝ f I)
    (w x:ι→ℝ) (hw:∀ i∈s,0≤w i) (hs:∑ i∈s,w i=1) (hx:∀ i∈s,x i∈I) :
    f (∑ i∈s,w i*x i)≤(∑ i∈s,w i*f (x i))-(∑ i∈s,w i*Fhat F (x i-(∑ j∈s,w j*x j))) := by
  let m:=∑ i∈s,w i*x i
  have hm:m∈I:=by simpa [m,smul_eq_mul] using hC.sum_mem hw hs hx
  have H:=Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (support hI f F h hd hm (hx i hi)) (hw i hi))
  have E:(∑ i∈s,w i*(f m+deriv f m*(x i-m)+Fhat F (x i-m)))=f m+∑ i∈s,w i*Fhat F (x i-m):=by
    simp_rw [mul_add,mul_sub]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul]
    have A:(∑ i∈s,w i*(deriv f m*x i))=deriv f m*m:=by
      simp_rw [show ∀ i,w i*(deriv f m*x i)=deriv f m*(w i*x i) by intro;ring]
      rw [←Finset.mul_sum]
    rw [A,←Finset.sum_mul,hs,one_mul,sub_self,add_zero]
  rw [E] at H
  change f m≤_
  linarith
#print axioms support
#print axioms solution
end LeanMathProofs.Range0851_0900.N0864
