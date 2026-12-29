import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic
/- Li–Ren, JMI 20 (2026), Theorem 2.1 first displayed inequality pp.362–363.
   doi:10.7153/jmi-2026-20-22. Arbitrary interval, grid index.
   Only the theorem’s principal grid inequality is encoded here. -/
namespace LeanMathProofs.Range1001_1050.N1022
def mix (x y t : ℝ) := (1-t)*x+t*y
def gap (h f : ℝ→ℝ) (x y t : ℝ) := h (1-t)*f x+h t*f y-f (mix x y t)
def HC (I:Set ℝ) (h f:ℝ→ℝ) := ∀ x∈I, ∀ y∈I, ∀ t∈Set.Icc (0:ℝ) 1,
  f (mix x y t) ≤ h (1-t)*f x+h t*f y
private theorem mix_mem {I:Set ℝ} (hI:Convex ℝ I) {x y t:ℝ}
    (hx:x∈I) (hy:y∈I) (ht:t∈Set.Icc (0:ℝ) 1) : mix x y t∈I := by
  apply hI hx hy (show 0≤1-t by linarith [ht.2]) ht.1
    (by ring)
private theorem coeff (h:ℝ→ℝ)
    (ha:∀ a b:ℝ,0≤a→0≤b→h a+h b≤h (a+b))
    (hm:∀ a b:ℝ,0≤a→0≤b→h a*h b≤h (a*b))
    {u v t:ℝ} (hu:0≤u) (hv:0≤v) (ht:t∈Set.Icc (0:ℝ) 1) :
    h (1-t)*h u+h t*h v≤h (mix u v t) := by
  have h1:0≤1-t:=by linarith [ht.2]
  exact (add_le_add (hm _ _ h1 hu) (hm _ _ ht.1 hv)).trans
    (ha _ _ (mul_nonneg h1 hu) (mul_nonneg ht.1 hv))
private theorem general (I:Set ℝ) (h f:ℝ→ℝ)
    (hI:Convex ℝ I) (hf:HC I h f) (hn:∀ x∈I,0≤f x)
    (ha:∀ a b:ℝ,0≤a→0≤b→h a+h b≤h (a+b))
    (hm:∀ a b:ℝ,0≤a→0≤b→h a*h b≤h (a*b))
    {x y u v t:ℝ} (hx:x∈I) (hy:y∈I)
    (hu:u∈Set.Icc (0:ℝ) 1) (hv:v∈Set.Icc (0:ℝ) 1) (ht:t∈Set.Icc (0:ℝ) 1) :
    h (1-t)*gap h f x y u+h t*gap h f x y v≤gap h f x y (mix u v t) := by
  have H:=hf _ (mix_mem hI hx hy hu) _ (mix_mem hI hx hy hv) t ht
  have E:mix (mix x y u) (mix x y v) t=mix x y (mix u v t):=by unfold mix;ring
  rw [E] at H
  have C:=coeff h ha hm hu.1 hv.1 ht
  have D:=coeff h ha hm (show 0≤1-u by linarith [hu.2]) (show 0≤1-v by linarith [hv.2]) ht
  rw [show mix (1-u) (1-v) t=1-mix u v t by unfold mix;ring] at D
  have C':=(mul_le_mul_of_nonneg_right C (hn y hy))
  have D':=(mul_le_mul_of_nonneg_right D (hn x hx))
  unfold gap
  linarith only [H,C',D']
theorem solution (I:Set ℝ) (h f:ℝ→ℝ)
    (hI:Convex ℝ I) (hf:HC I h f) (hn:∀ x∈I,0≤f x)
    (ha:∀ a b:ℝ,0≤a→0≤b→h a+h b≤h (a+b))
    (hm:∀ a b:ℝ,0≤a→0≤b→h a*h b≤h (a*b))
    (x y:ℝ) (hx:x∈I) (hy:y∈I) (n j:ℕ) (hj:j<n) (η:ℝ)
    (hη:η∈Set.Icc ((j:ℝ)/n) ((j+1:ℝ)/n)) :
    f (mix x y η)+ h ((n:ℝ)*η-j)*gap h f x y ((j+1:ℝ)/n)
      +h ((j+1:ℝ)-n*η)*gap h f x y ((j:ℝ)/n) ≤ h (1-η)*f x+h η*f y := by
  have hp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hj':(j:ℝ)+1≤n:=by exact_mod_cast hj
  have hu:((j:ℝ)/n)∈Set.Icc (0:ℝ) 1:=⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩
  have hv:((j+1:ℝ)/n)∈Set.Icc (0:ℝ) 1:=⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩
  have ht:((n:ℝ)*η-j)∈Set.Icc (0:ℝ) 1:=by
    constructor
    · have H:=(div_le_iff₀ hp).mp hη.1
      linarith
    · have H:=(le_div_iff₀ hp).mp hη.2
      linarith
  have H:=general I h f hI hf hn ha hm hx hy hu hv ht
  rw [show mix ((j:ℝ)/n) ((j+1:ℝ)/n) ((n:ℝ)*η-j)=η by unfold mix;field_simp;ring] at H
  rw [show 1-((n:ℝ)*η-j)=(j+1:ℝ)-n*η by ring] at H
  unfold gap at H ⊢
  linarith
#print axioms solution
end LeanMathProofs.Range1001_1050.N1022
