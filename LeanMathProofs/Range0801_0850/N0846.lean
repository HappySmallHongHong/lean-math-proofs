import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
/- L. Horváth, JMI18 (2024), Proposition 7 p.311,
   https://files.ele-math.com/articles/jmi-18-17.pdf#page=25.
   Monotonicity of coordinate-convex divergence under independent partitions. -/
namespace LeanMathProofs.Range0801_0850.N0846
open Set Finset
open scoped BigOperators
noncomputable def divergence {ι κ:Type*} [Fintype ι] [Fintype κ]
    (f:ℝ→ℝ→ℝ) (p q:ι→ℝ) (r s:κ→ℝ):ℝ :=
  ∑ i,∑ j,q i*s j*f (p i/q i) (r j/s j)
noncomputable def coarse {ι α:Type*} [Fintype ι] [DecidableEq α] (g:ι→α) (p:ι→ℝ) (a:α):ℝ :=
  ∑ i∈univ.filter (fun i=>g i=a),p i
private theorem coarse_pos {ι α:Type*} [Fintype ι] [DecidableEq α]
    (g:ι→α) (hg:Function.Surjective g) (p:ι→ℝ) (hp:∀ i,0<p i) (a:α) :
    0<coarse g p a := by
  obtain ⟨i,hi⟩:=hg a
  exact sum_pos (fun j _=>hp j) ⟨i,by simp [hi]⟩
private theorem coarsen1 {ι α:Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (g:ι→α) (hg:Function.Surjective g) (p q:ι→ℝ) (hp:∀ i,0<p i) (hq:∀ i,0<q i)
    (f:ℝ→ℝ) (hf:ConvexOn ℝ (Set.Ioi 0) f) :
    (∑ a,coarse g q a*f (coarse g p a/coarse g q a))≤∑ i,q i*f (p i/q i) := by
  have H (a:α) : coarse g q a*f (coarse g p a/coarse g q a)≤
      ∑ i∈univ.filter (fun i=>g i=a),q i*f (p i/q i) := by
    let T:=univ.filter (fun i=>g i=a)
    let Q:=coarse g q a
    let P:=coarse g p a
    have hQ:0<Q := coarse_pos g hg q hq a
    have hw:∀ i∈T,0≤q i/Q := fun i _=>div_nonneg (hq i).le hQ.le
    have h1 : (∑ i∈T,q i/Q)=1 := by
      rw [←sum_div];change Q/Q=1;exact div_self hQ.ne'
    have J:=hf.map_sum_le (t:=T) hw h1 (fun i _=>show p i/q i∈Set.Ioi 0 from div_pos (hp i) (hq i))
    simp only [smul_eq_mul] at J
    have E:(∑ i∈T,q i/Q*(p i/q i))=P/Q := by
      change (∑ i∈T,q i/Q*(p i/q i))=(∑ i∈T,p i)/Q
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      field_simp [(hq i).ne',hQ.ne']; ring
    rw [E] at J
    have A:=mul_le_mul_of_nonneg_left J hQ.le
    have B:Q*(∑ i∈T,q i/Q*f (p i/q i))=∑ i∈T,q i*f (p i/q i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      field_simp [hQ.ne']
    rw [B] at A
    exact A
  calc
    _≤∑ a,∑ i∈univ.filter (fun i=>g i=a),q i*f (p i/q i) := sum_le_sum (fun a _=>H a)
    _=_ := by
      exact Finset.sum_fiberwise univ g (fun i=>q i*f (p i/q i))
theorem solution {ι κ α β:Type*}
    [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f:ℝ→ℝ→ℝ) (hf1:∀ y>0,ConvexOn ℝ (Set.Ioi 0) (fun x=>f x y))
    (hf2:∀ x>0,ConvexOn ℝ (Set.Ioi 0) (f x))
    (p q:ι→ℝ) (r s:κ→ℝ) (hp:∀ i,0<p i) (hq:∀ i,0<q i) (hr:∀ j,0<r j) (hs:∀ j,0<s j)
    (g:ι→α) (h:κ→β) (hg:Function.Surjective g) (hh:Function.Surjective h) :
    divergence f (coarse g p) (coarse g q) (coarse h r) (coarse h s)≤divergence f p q r s := by
  unfold divergence
  calc
    _≤∑ a,∑ j,coarse g q a*s j*f (coarse g p a/coarse g q a) (r j/s j) := by
      apply sum_le_sum
      intro a _
      have A:=coarse_pos g hg q hq a
      have B:=coarse_pos g hg p hp a
      have H:=coarsen1 h hh r s hr hs (f (coarse g p a/coarse g q a)) (hf2 _ (div_pos B A))
      have Q:=mul_le_mul_of_nonneg_left H A.le
      simp only [mul_sum] at Q
      simpa only [mul_assoc] using Q
    _≤_ := by
      rw [sum_comm (s:=univ) (t:=univ),sum_comm (s:=univ) (t:=univ) (f:=fun i j=>q i*s j*f (p i/q i) (r j/s j))]
      apply sum_le_sum
      intro j _
      have H:=coarsen1 g hg p q hp hq (fun x=>f x (r j/s j)) (hf1 _ (div_pos (hr j) (hs j)))
      have Q:=mul_le_mul_of_nonneg_left H (hs j).le
      simp only [mul_sum] at Q
      convert Q using 1 <;> apply sum_congr rfl <;> intro i _ <;> ring
#print axioms solution
end LeanMathProofs.Range0801_0850.N0846
