import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Chesneau (2026), Theorem 2.1, DOI 10.15849/ijopcm.v19i4.99.
https://ijopcm.zuj.edu.jo/index.php/IJOPCM/article/download/99/60/351#page=2 -/
namespace LeanMathProofs.Range0251_0300.N0287
private theorem titu (a b c x y z : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    (a+b+c)^2/(a*x+b*y+c*z)≤a/x+b/y+c/z := by
  have he : (a/x+b/y+c/z)*(a*x+b*y+c*z)-(a+b+c)^2 =
    a*b*(x-y)^2/(x*y)+b*c*(y-z)^2/(y*z)+c*a*(z-x)^2/(z*x) := by
    field_simp [hx.ne',hy.ne',hz.ne']
    ring
  have h : 0≤a*b*(x-y)^2/(x*y)+b*c*(y-z)^2/(y*z)+c*a*(z-x)^2/(z*x) := by positivity
  apply (div_le_iff₀ (show 0<a*x+b*y+c*z by positivity)).2
  linarith
theorem solution (a b c α β γ : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ) (hs : 0<α+β+γ) (h : 2*α≤β+γ) :
    3/(α+β+γ) ≤ a/(α*a+β*b+γ*c)+b/(α*b+β*c+γ*a)+c/(α*c+β*a+γ*b) := by
  let x := α*a+β*b+γ*c
  let y := α*b+β*c+γ*a
  let z := α*c+β*a+γ*b
  have pos (u v w : ℝ) (hu : 0<u) (hv : 0<v) (hw : 0<w) : 0<α*u+β*v+γ*w := by
    rcases lt_or_eq_of_le hα with hp|hp
    · positivity
    · rcases lt_or_eq_of_le hβ with hq|hq
      · positivity
      · have hr : 0<γ := by linarith
        positivity
  have hx : 0<x := pos a b c ha hb hc
  have hy : 0<y := pos b c a hb hc ha
  have hz : 0<z := pos c a b hc ha hb
  have he : (α+β+γ)*(a+b+c)^2-3*(a*x+b*y+c*z) =
      (β+γ-2*α)*((a-b)^2+(b-c)^2+(c-a)^2)/2 := by dsimp [x,y,z]; ring
  have hn : 0≤(β+γ-2*α)*((a-b)^2+(b-c)^2+(c-a)^2)/2 := by
    have : 0≤β+γ-2*α := by linarith
    positivity
  have h1 : 3/(α+β+γ) ≤ (a+b+c)^2/(a*x+b*y+c*z) := by
    apply (div_le_div_iff₀ hs (show 0<a*x+b*y+c*z by positivity)).2
    rw [mul_comm ((a+b+c)^2) (α+β+γ)]
    exact sub_nonneg.mp (he.symm ▸ hn)
  exact h1.trans (titu a b c x y z ha hb hc hx hy hz)
theorem uniform_weights (a b c w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) :
    a/(w*a+w*b+w*c)+b/(w*b+w*c+w*a)+c/(w*c+w*a+w*b)=3/(w+w+w) := by
  have he : w*a+w*b+w*c=w*(a+b+c) := by ring
  rw [he,show w*b+w*c+w*a=w*(a+b+c) by ring,show w*c+w*a+w*b=w*(a+b+c) by ring]
  field_simp [ne_of_gt hw,ne_of_gt (show 0<a+b+c by positivity)]
  ring
theorem uniform_bases (a α β γ : ℝ) (ha : 0<a) (hs : 0<α+β+γ) :
    a/(α*a+β*a+γ*a)+a/(α*a+β*a+γ*a)+a/(α*a+β*a+γ*a)=3/(α+β+γ) := by
  rw [show α*a+β*a+γ*a=(α+β+γ)*a by ring]
  field_simp [ha.ne',hs.ne']
  ring
#print axioms solution
#print axioms uniform_weights
#print axioms uniform_bases
end LeanMathProofs.Range0251_0300.N0287
