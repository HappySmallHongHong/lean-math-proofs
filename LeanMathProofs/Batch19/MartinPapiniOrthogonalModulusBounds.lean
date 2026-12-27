import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic
/- Martín–Papini, Mathematical Inequalities & Applications 27 (2024),
 Theorem 4 parts (1)–(4), pp406–407, DOI 10.7153/mia-2024-27-28.
 Exact first three inequalities relating Birkhoff-orthogonal unit sums to
 moduli of convexity and smoothness. The paper establishes continuity
 and monotonicity of the smoothness modulus in Proposition 1(5).
 Part (4) also follows wherever the convexity modulus is continuous
 at the upper extremum, or where that extremum is attained. -/
namespace MartinPapiniOrthogonalModulusBounds
open Set
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def orth (x y:X):Prop := ∀ t:ℝ,‖x‖≤‖x+t • y‖
def sums (X:Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set ℝ :=
  {r|∃ x y:X,‖x‖=1∧‖y‖=1∧orth x y∧r=‖x+y‖}
def low (X:Type*) [NormedAddCommGroup X] (e:ℝ):Set ℝ:=
  {r|∃ x y:X,‖x‖≤1∧‖y‖≤1∧e≤‖x-y‖∧r=1-‖x+y‖/2}
def high (X:Type*) [NormedAddCommGroup X] (e:ℝ):Set ℝ:=
  {r|∃ x y:X,1≤‖x‖∧1≤‖y‖∧‖x-y‖≤e∧r=1-‖x+y‖/2}
private theorem neg_orth (x y:X) (h:orth x y):orth x (-y):=by
  intro t
  simpa only [smul_neg,neg_smul] using h (-t)
theorem solution (δ ρ:ℝ→ℝ) (lo hi:ℝ)
    (hlo:IsGLB (sums X) lo) (hhi:IsLUB (sums X) hi)
    (hn:(sums X).Nonempty)
    (hd:∀ e∈Icc (0:ℝ) 2,IsGLB (low X e) (δ e))
    (hr:∀ e∈Icc (0:ℝ) 2,IsLUB (high X e) (ρ e))
    (hc:ContinuousOn ρ (Icc (0:ℝ) 2)) :
    2*(1-ρ lo)≤hi ∧ hi≤2*(1-δ lo) ∧ 2*(1-ρ hi)≤lo ∧
    ((ContinuousOn δ (Icc (0:ℝ) hi) ∨ hi∈sums X)→lo≤2*(1-δ hi)) := by
  have hsum (r:ℝ) (h:r∈sums X):r∈Icc (1:ℝ) 2:=by
    obtain ⟨x,y,hx,hy,ho,rfl⟩:=h
    have H:=ho 1
    rw [one_smul,hx] at H
    exact ⟨H,(norm_add_le x y).trans (by rw [hx,hy];norm_num)⟩
  have h1:1≤lo:=hlo.2 fun r hr=> (hsum r hr).1
  have h2:hi≤2:=hhi.2 fun r hr=>(hsum r hr).2
  obtain ⟨r,hrmem⟩:=hn
  have hh:lo≤hi:=(hlo.1 hrmem).trans (hhi.1 hrmem)
  have hl:lo∈Icc (0:ℝ) 2:=⟨by linarith,hh.trans h2⟩
  have hu:hi∈Icc (0:ℝ) 2:=⟨by linarith,h2⟩
  have diff_mem (x y:X) (hx:‖x‖=1) (hy:‖y‖=1) (ho:orth x y):‖x-y‖∈sums X:=
    ⟨x,-y,hx,by rw [norm_neg,hy],neg_orth x y ho,by rw [sub_eq_add_neg]⟩
  have P (r:ℝ) (hr':r∈sums X):2*(1-ρ r)≤hi:=by
    obtain ⟨x,y,hx,hy,ho,rfl⟩:=hr'
    have E:‖x- -y‖=‖x+y‖:=by rw [sub_neg_eq_add]
    have G:‖x+y‖∈Icc (0:ℝ) 2:=⟨norm_nonneg _,by linarith [norm_add_le x y]⟩
    have H:1-‖x-y‖/2≤ρ ‖x+y‖:=(hr _ G).1
      ⟨x,-y,hx.ge,by rw [norm_neg,hy],E.le,by simp only [sub_eq_add_neg]⟩
    linarith [hhi.1 (diff_mem x y hx hy ho)]
  have C:IsClosed {r:ℝ|r∈Icc (0:ℝ) 2∧2*(1-ρ r)≤hi}:=by
    have hc':ContinuousOn (fun r=>2*(1-ρ r)) (Icc (0:ℝ) 2):=
      continuousOn_const.mul (continuousOn_const.sub hc)
    exact isClosed_Icc.isClosed_le hc' continuousOn_const
  have Hsub:sums X⊆{r:ℝ|r∈Icc (0:ℝ) 2∧2*(1-ρ r)≤hi}:=by
    intro r hr
    exact ⟨⟨(by linarith [(hsum r hr).1]),(hsum r hr).2⟩,P r hr⟩
  have Hfirst:2*(1-ρ lo)≤hi:= (closure_minimal Hsub C (hlo.mem_closure ⟨r,hrmem⟩)).2
  refine ⟨Hfirst,?_,?_,?_⟩
  · apply hhi.2
    rintro r ⟨x,y,hx,hy,ho,rfl⟩
    have H:δ lo≤1-‖x+y‖/2:=(hd _ hl).1 ⟨x,y,hx.le,hy.le,hlo.1 (diff_mem x y hx hy ho),rfl⟩
    linarith
  · apply hlo.2
    rintro r ⟨x,y,hx,hy,ho,rfl⟩
    have H:1-‖x+y‖/2≤ρ hi:=(hr _ hu).1 ⟨x,y,hx.ge,hy.ge,hhi.1 (diff_mem x y hx hy ho),rfl⟩
    linarith
  · have Q (r:ℝ) (hr':r∈sums X):lo≤2*(1-δ r):=by
      obtain ⟨x,y,hx,hy,ho,rfl⟩:=hr'
      have H:‖x+y‖∈Icc (0:ℝ) 2:=⟨norm_nonneg _,by linarith [norm_add_le x y]⟩
      have D:δ ‖x+y‖≤1-‖x-y‖/2:=(hd _ H).1
        ⟨x,-y,hx.le,by rw [norm_neg,hy],by rw [sub_neg_eq_add],by simp only [sub_eq_add_neg]⟩
      linarith [hlo.1 (diff_mem x y hx hy ho)]
    rintro (hcδ|hatt)
    · have Cδ:IsClosed {r:ℝ|r∈Icc (0:ℝ) hi∧lo≤2*(1-δ r)}:=by
        have hp:ContinuousOn (fun r=>2*(1-δ r)) (Icc (0:ℝ) hi):=
          continuousOn_const.mul (continuousOn_const.sub hcδ)
        exact isClosed_Icc.isClosed_le continuousOn_const hp
      have Hsubδ:sums X⊆{r:ℝ|r∈Icc (0:ℝ) hi∧lo≤2*(1-δ r)}:=by
        intro t ht
        exact ⟨⟨by linarith [(hsum t ht).1],hhi.1 ht⟩,Q t ht⟩
      exact (closure_minimal Hsubδ Cδ (hhi.mem_closure ⟨r,hrmem⟩)).2
    · exact Q hi hatt
#print axioms solution
end MartinPapiniOrthogonalModulusBounds
