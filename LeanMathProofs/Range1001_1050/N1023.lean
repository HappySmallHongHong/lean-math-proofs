import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic
/- Li–Ren JMI20 (2026), Theorem 2.2 main inequality p364.
 DOI 10.7153/jmi-2026-20-22. Independent proof: whenever the nonnegative
 h-convex f is nonzero, h's binary weights sum exactly to one. -/
namespace LeanMathProofs.Range1001_1050.N1023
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

private theorem weights (I:Set ℝ) (h f:ℝ→ℝ) (hf:HC I h f)
    (ha:∀ a b:ℝ,0≤a→0≤b→h a+h b≤h (a+b))
    (hm:∀ a b:ℝ,0≤a→0≤b→h a*h b≤h (a*b))
    {z:ℝ} (hz:z∈I) (hp:0<f z) {t:ℝ} (ht:t∈Set.Icc (0:ℝ) 1) :
    h (1-t)+h t=1 := by
  have H:=hf z hz z hz t ht
  rw [show mix z z t=z by unfold mix;ring] at H
  have hge:1≤h (1-t)+h t:=by
    by_contra! hh
    have :=mul_lt_mul_of_pos_right hh hp
    nlinarith only [H,this]
  have H1:=ha (1-t) t (by linarith [ht.2]) ht.1
  rw [show 1-t+t=1 by ring] at H1
  have H2:=hm 1 1 (by norm_num) (by norm_num)
  simp only [one_mul] at H2
  have hle:h 1≤1:=by
    by_contra! hh
    have :=mul_lt_mul_of_pos_left hh (show 0<h 1 by linarith)
    nlinarith only [H2,this]
  linarith
private theorem general (I:Set ℝ) (h f:ℝ→ℝ) (hI:Convex ℝ I)
    (hf:HC I h f) (hn:∀ x∈I,0≤f x)
    (ha:∀ a b:ℝ,0≤a→0≤b→h a+h b≤h (a+b))
    (hm:∀ a b:ℝ,0≤a→0≤b→h a*h b≤h (a*b))
    {x y u v t:ℝ} (hx:x∈I) (hy:y∈I)
    (hu:u∈Set.Icc (0:ℝ) 1) (hv:v∈Set.Icc (0:ℝ) 1) (ht:t∈Set.Icc (0:ℝ) 1) :
    h (1-mix u v t)*f x+h (mix u v t)*f y ≤ f (mix x y (mix u v t))
    +h t*(h (1-v)*f x+h v*f y+f (mix y x v))
    +h (1-t)*(h (1-u)*f x+h u*f y+f (mix y x u))
    - f ((x+y)/2)/h (1/2) := by
  have hs:mix u v t∈Set.Icc (0:ℝ) 1 := by
    apply mix_mem (convex_Icc _ _) hu hv ht
  by_cases hz : ∃ z∈I,0<f z
  · obtain ⟨z,hz,hp⟩:=hz
    have W:=@weights I h f hf ha hm z hz hp
    have C:=coeff h ha hm hu.1 hv.1 ht
    have D:=coeff h ha hm (show 0≤1-u by linarith [hu.2]) (show 0≤1-v by linarith [hv.2]) ht
    rw [show mix (1-u) (1-v) t=1-mix u v t by unfold mix;ring] at D
    have Hsum : h (1-t)*h u+h t*h v+
      (h (1-t)*h (1-u)+h t*h (1-v))=h (mix u v t)+h (1-mix u v t) := by
      calc
        _ = h (1-t)*(h (1-u)+h u)+h t*(h (1-v)+h v) := by ring
        _ = 1 := by rw [W hu,W hv,mul_one,mul_one,W ht]
        _ = _ := by linarith [W hs]
    have C':h (1-t)*h u+h t*h v=h (mix u v t):=by linarith
    have D':h (1-t)*h (1-u)+h t*h (1-v)=h (1-mix u v t):=by linarith
    have H:=hf _ (mix_mem hI hy hx hu) _ (mix_mem hI hy hx hv) t ht
    rw [show mix (mix y x u) (mix y x v) t=mix y x (mix u v t) by unfold mix;ring] at H
    have T:=hf _ (mix_mem hI hx hy hs) _ (mix_mem hI hy hx hs) (1/2) (by norm_num)
    rw [show mix (mix x y (mix u v t)) (mix y x (mix u v t)) (1/2)=(x+y)/2 by unfold mix;ring,
      show (1:ℝ)-1/2=1/2 by norm_num] at T
    have half:=W (show (1/2:ℝ)∈Set.Icc (0:ℝ) 1 by norm_num)
    norm_num at half
    have T': f ((x+y)/2)/h (1/2)≤f (mix x y (mix u v t))+f (mix y x (mix u v t)):=by
      rw [div_le_iff₀ (show 0<h (1/2) by linarith)]
      nlinarith only [T]
    have CD:=congrArg (fun q=>q*f y) C'
    have DD:=congrArg (fun q=>q*f x) D'
    dsimp at CD DD
    nlinarith only [H,T',CD,DD]
  · push_neg at hz
    have Z (z:ℝ) (hz':z∈I):f z=0:=le_antisymm (hz z hz') (hn z hz')
    have hmxy : (x+y)/2∈I:=by
      convert mix_mem hI hx hy (show (1/2:ℝ)∈Set.Icc (0:ℝ) 1 by norm_num) using 1
      unfold mix;ring
    rw [Z x hx,Z y hy,Z _ (mix_mem hI hx hy hs),Z _ (mix_mem hI hy hx hv),
      Z _ (mix_mem hI hy hx hu),Z _ hmxy]
    simp
theorem solution (I:Set ℝ) (h f:ℝ→ℝ)
    (hI:Convex ℝ I) (hf:HC I h f) (hn:∀ x∈I,0≤f x)
    (ha:∀ a b:ℝ,0≤a→0≤b→h a+h b≤h (a+b))
    (hm:∀ a b:ℝ,0≤a→0≤b→h a*h b≤h (a*b))
    (x y:ℝ) (hx:x∈I) (hy:y∈I) (n j:ℕ) (hj:j<n) (η:ℝ)
    (hη:η∈Set.Icc ((j:ℝ)/n) ((j+1:ℝ)/n)) :
    h (1-η)*f x+h η*f y≤f (mix x y η)
    +h ((n:ℝ)*η-j)*(h (1-(j+1:ℝ)/n)*f x+h ((j+1:ℝ)/n)*f y+f (mix y x ((j+1:ℝ)/n)))
    +h ((j+1:ℝ)-n*η)*(h (1-(j:ℝ)/n)*f x+h ((j:ℝ)/n)*f y+f (mix y x ((j:ℝ)/n)))
    -f ((x+y)/2)/h (1/2) := by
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
  exact H
#print axioms solution
end LeanMathProofs.Range1001_1050.N1023
