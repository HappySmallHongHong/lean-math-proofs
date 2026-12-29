import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/- Nikolova–Varošanec, JMI12 (2018), Theorem 6 Eq(8)–(11) p328,
   https://files.ele-math.com/articles/jmi-12-24.pdf#page=4.
   Variable-bound Pólya–Szegő inequalities on a linear class. -/
namespace LeanMathProofs.Range0951_1000.N0972
set_option maxHeartbeats 600000
variable {ι:Type*} (S:Submodule ℝ (ι→ℝ))
theorem solution (A B:S→ₗ[ℝ]ℝ)
    (hA:∀ x:S,(∀ i,0≤x.val i)→0≤A x) (hB:∀ x:S,(∀ i,0≤x.val i)→0≤B x)
    (one U V W:S) (f g p1 p2 q1 q2:ι→ℝ)
    (h:∀ i,0<p1 i∧p1 i≤f i∧f i≤p2 i∧0<q1 i∧q1 i≤g i∧g i≤q2 i)
    (h1:∀ i,one.val i=1)
    (hU:∀ i,U.val i=q1 i*q2 i*f i^2)
    (hV:∀ i,V.val i=p1 i*p2 i*g i^2)
    (hW:∀ i,W.val i=(p1 i*q1 i+p2 i*q2 i)*f i*g i) :
    (B one*A U+A one*B U)*(A one*B V+B one*A V)≤(B one*A W+A one*B W)^2/4 ∧
    A one*B one*(A U+A V)*(B U+B V)≤(B one*A W+A one*B W)^2/4 ∧
    A one*B one*Real.sqrt (A U*A V*B U*B V)≤(B one*A W+A one*B W)^2/16 ∧
    A U*A V≤(A W)^2/4 := by
  have hn1:∀ i,0≤one.val i:=by intro i;rw [h1];norm_num
  have hu:∀ i,0≤U.val i:=by
    intro i;rw [hU];rcases h i with ⟨_,_,_,H,K,L⟩
    exact mul_nonneg (mul_nonneg H.le (H.le.trans (K.trans L))) (sq_nonneg _)
  have hv:∀ i,0≤V.val i:=by
    intro i;rw [hV];rcases h i with ⟨H,K,L,_,_,_⟩
    exact mul_nonneg (mul_nonneg H.le (H.le.trans (K.trans L))) (sq_nonneg _)
  have hw:∀ i,0≤(W-U-V).val i:=by
    intro i
    change 0≤W.val i-U.val i-V.val i
    rw [hW,hU,hV]
    rcases h i with ⟨hp,hl,hu,hq,gl,gu⟩
    have hp2:0≤p2 i:=hp.le.trans (hl.trans hu)
    have hq2:0≤q2 i:=hq.le.trans (gl.trans gu)
    have hf:0≤f i:=hp.le.trans hl
    have hg:0≤g i:=hq.le.trans gl
    have P:0≤p2 i*g i-q1 i*f i:=sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hu hq.le).trans (by rw [mul_comm (q1 i)]; exact mul_le_mul_of_nonneg_left gl hp2))
    have Q:0≤q2 i*f i-p1 i*g i:=sub_nonneg.mpr ((mul_le_mul_of_nonneg_left gu hp.le).trans (by rw [mul_comm (p1 i)]; exact mul_le_mul_of_nonneg_left hl hq2))
    nlinarith only [mul_nonneg P Q]
  have NA:=hA one hn1
  have NB:=hB one hn1
  have AU:=hA U hu
  have AV:=hA V hv
  have BU:=hB U hu
  have BV:=hB V hv
  have AW:=hA _ hw
  have BW:=hB _ hw
  simp only [map_sub] at AW BW
  let a:=A one
  let b:=B one
  let x:=A U
  let y:=A V
  let z:=B U
  let t:=B V
  let c:=B one*A W+A one*B W
  have H:b*x+a*z+b*y+a*t≤c:=by
    dsimp [a,b,x,y,z,t,c]
    linarith only [mul_nonneg NB AW,mul_nonneg NA BW]
  have hx:0≤b*x+a*z:=by dsimp [b,x,a,z];positivity
  have hy:0≤b*y+a*t:=by dsimp [b,y,a,t];positivity
  have hc:0≤c:=by nlinarith only [H,hx,hy]
  have AM (u v w:ℝ) (hu:0≤u) (hv:0≤v) (hw:u+v≤w) : u*v≤w^2/4 := by
    have hw0:0≤w:=(add_nonneg hu hv).trans hw
    have P: (u+v)^2≤w^2 := (sq_le_sq₀ (add_nonneg hu hv) hw0).2 hw
    nlinarith only [P,sq_nonneg (u-v)]
  have hX:(b*x+a*z)*(b*y+a*t)≤c^2/4:=AM _ _ _ hx hy (by linarith only [H])
  have hY:a*b*(x+y)*(z+t)≤c^2/4:=by
    have P:0≤b*(x+y):=by dsimp [b,x,y];positivity
    have Q:0≤a*(z+t):=by dsimp [a,z,t];positivity
    have H':=AM _ _ _ P Q (by nlinarith only [H] : b*(x+y)+a*(z+t)≤c)
    nlinarith only [H']
  have hR:0≤x*y*z*t:=by dsimp [x,y,z,t];positivity
  have hR' := Real.sq_sqrt hR
  have h4:4*Real.sqrt (x*y*z*t)≤(x+y)*(z+t):=by
    have H1:4*x*y≤(x+y)^2:=by nlinarith only [sq_nonneg (x-y)]
    have H2:4*z*t≤(z+t)^2:=by nlinarith only [sq_nonneg (z-t)]
    have P:=mul_le_mul H1 H2 (by dsimp [z,t]; positivity :0≤4*z*t) (sq_nonneg (x+y))
    apply (sq_le_sq₀ (by positivity) (by dsimp [x,y,z,t];positivity)).mp
    rw [mul_pow,hR']
    nlinarith only [P]
  have hZ:a*b*Real.sqrt (x*y*z*t)≤c^2/16:=by
    have H':=mul_le_mul_of_nonneg_left h4 (mul_nonneg NA NB)
    nlinarith only [H',hY]
  have hW':A U*A V≤(A W)^2/4:=AM _ _ _ AU AV (by linarith only [AW])
  exact ⟨by simpa [a,b,x,y,z,t,c,add_comm] using hX,hY,hZ,hW'⟩
#print axioms solution
end LeanMathProofs.Range0951_1000.N0972
