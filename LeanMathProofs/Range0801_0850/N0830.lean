import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
/- S. S. Dragomir, Journal of Inequalities and Applications 2012:276,
   Theorem 5 Eq.(2.1), https://doi.org/10.1186/1029-242X-2012-276.
   All four monotonicity/convexity combinations for v·φ(h/v).
   Addition-closed domain suffices; no scalar closure at zero (positive v). -/
namespace LeanMathProofs.Range0801_0850.N0830
open Set
def Super {E:Type*} [Add E] (S:Set E) (h:E→ℝ) := ∀ x∈S,∀ y∈S,h x+h y≤h (x+y)
def Sub {E:Type*} [Add E] (S:Set E) (h:E→ℝ) := ∀ x∈S,∀ y∈S,h (x+y)≤h x+h y
noncomputable def eta {E:Type*} (h v:E→ℝ) (φ:ℝ→ℝ) (x:E) := v x*φ (h x/v x)
private theorem scalar (φ:ℝ→ℝ) (a b u w z:ℝ)
    (ha:0<a) (hb:0<b) (hu:0≤u) (hw:0≤w) (hz:0≤z) :
    (u+w≤z → ConcaveOn ℝ (Ici 0) φ → MonotoneOn φ (Ici 0) →
      a*φ (u/a)+b*φ (w/b)≤(a+b)*φ (z/(a+b))) ∧
    (z≤u+w → ConvexOn ℝ (Ici 0) φ → MonotoneOn φ (Ici 0) →
      (a+b)*φ (z/(a+b))≤a*φ (u/a)+b*φ (w/b)) ∧
    (u+w≤z → ConvexOn ℝ (Ici 0) φ → AntitoneOn φ (Ici 0) →
      (a+b)*φ (z/(a+b))≤a*φ (u/a)+b*φ (w/b)) ∧
    (z≤u+w → ConcaveOn ℝ (Ici 0) φ → AntitoneOn φ (Ici 0) →
      a*φ (u/a)+b*φ (w/b)≤(a+b)*φ (z/(a+b))) := by
  have hd:0<a+b := by positivity
  let t:=a/(a+b)
  let s:=b/(a+b)
  have ht:0≤t := by positivity
  have hs:0≤s := by positivity
  have H:t+s=1 := by dsimp [t,s];rw [←add_div,div_self hd.ne']
  have E:t*(u/a)+s*(w/b)=(u+w)/(a+b) := by dsimp [t,s];field_simp [ha.ne',hb.ne',hd.ne'];ring
  have W:(a+b)*(t*φ (u/a)+s*φ (w/b))=a*φ (u/a)+b*φ (w/b) := by dsimp [t,s];field_simp [hd.ne']
  have hum:u/a∈Ici (0:ℝ) := div_nonneg hu ha.le
  have hwm:w/b∈Ici (0:ℝ) := div_nonneg hw hb.le
  have hzm:z/(a+b)∈Ici (0:ℝ) := div_nonneg hz hd.le
  have hsum:(u+w)/(a+b)∈Ici (0:ℝ) := div_nonneg (add_nonneg hu hw) hd.le
  have cj (hc:ConvexOn ℝ (Ici 0) φ) : (a+b)*φ ((u+w)/(a+b))≤a*φ (u/a)+b*φ (w/b) := by
    have A:=hc.2 hum hwm ht hs H
    simp only [smul_eq_mul,E] at A
    have B:=mul_le_mul_of_nonneg_left A hd.le
    rwa [W] at B
  have cc (hc:ConcaveOn ℝ (Ici 0) φ) : a*φ (u/a)+b*φ (w/b)≤(a+b)*φ ((u+w)/(a+b)) := by
    have A:=hc.2 hum hwm ht hs H
    simp only [smul_eq_mul,E] at A
    have B:=mul_le_mul_of_nonneg_left A hd.le
    rwa [W] at B
  refine ⟨?_,?_,?_,?_⟩
  · intro h hc hm
    exact (cc hc).trans (mul_le_mul_of_nonneg_left (hm hsum hzm (div_le_div_of_nonneg_right h hd.le)) hd.le)
  · intro h hc hm
    exact (mul_le_mul_of_nonneg_left (hm hzm hsum (div_le_div_of_nonneg_right h hd.le)) hd.le).trans (cj hc)
  · intro h hc hm
    exact (mul_le_mul_of_nonneg_left (hm hsum hzm (div_le_div_of_nonneg_right h hd.le)) hd.le).trans (cj hc)
  · intro h hc hm
    exact (cc hc).trans (mul_le_mul_of_nonneg_left (hm hzm hsum (div_le_div_of_nonneg_right h hd.le)) hd.le)
theorem solution {E:Type*} [Add E] (S:Set E) (h v:E→ℝ) (φ:ℝ→ℝ)
    (hS:∀ x∈S,∀ y∈S,x+y∈S) (hv:∀ x∈S,0<v x)
    (ha:∀ x∈S,∀ y∈S,v (x+y)=v x+v y) (hn:∀ x∈S,0≤h x) :
    (Super S h → ConcaveOn ℝ (Ici 0) φ → MonotoneOn φ (Ici 0) → Super S (eta h v φ)) ∧
    (Sub S h → ConvexOn ℝ (Ici 0) φ → MonotoneOn φ (Ici 0) → Sub S (eta h v φ)) ∧
    (Super S h → ConvexOn ℝ (Ici 0) φ → AntitoneOn φ (Ici 0) → Sub S (eta h v φ)) ∧
    (Sub S h → ConcaveOn ℝ (Ici 0) φ → AntitoneOn φ (Ici 0) → Super S (eta h v φ)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro H hc hm x hx y hy
    unfold eta
    rw [ha x hx y hy]
    exact (scalar φ _ _ _ _ _ (hv x hx) (hv y hy) (hn x hx) (hn y hy) (hn _ (hS x hx y hy))).1 (H x hx y hy) hc hm
  · intro H hc hm x hx y hy
    unfold eta
    rw [ha x hx y hy]
    exact (scalar φ _ _ _ _ _ (hv x hx) (hv y hy) (hn x hx) (hn y hy) (hn _ (hS x hx y hy))).2.1 (H x hx y hy) hc hm
  · intro H hc hm x hx y hy
    unfold eta
    rw [ha x hx y hy]
    exact (scalar φ _ _ _ _ _ (hv x hx) (hv y hy) (hn x hx) (hn y hy) (hn _ (hS x hx y hy))).2.2.1 (H x hx y hy) hc hm
  · intro H hc hm x hx y hy
    unfold eta
    rw [ha x hx y hy]
    exact (scalar φ _ _ _ _ _ (hv x hx) (hv y hy) (hn x hx) (hn y hy) (hn _ (hS x hx y hy))).2.2.2 (H x hx y hy) hc hm
#print axioms solution
end LeanMathProofs.Range0801_0850.N0830
