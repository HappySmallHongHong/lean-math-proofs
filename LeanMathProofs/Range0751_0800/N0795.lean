import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- M. K. Shihab and P. A. Kluza, JMI 19 (2025), Thm 3.3,
   pp.1150–1151, https://files.ele-math.com/articles/jmi-19-73.pdf#page=6.
   Geometric convexity iff geometric secant order and positive
   exponential supporting ratios (ordinary real powers). -/
namespace LeanMathProofs.Range0751_0800.N0795
open Set
def GC (f:ℝ→ℝ) := ∀ x y t:ℝ, 0<x→0<y→0≤t→t≤1→f (x^t*y^(1-t))≤(f x)^t*(f y)^(1-t)
noncomputable def L (f:ℝ→ℝ) (x:ℝ) := Real.log (f (Real.exp x))
private theorem equiv (f:ℝ→ℝ) (hf:∀ x>0,0<f x) : GC f ↔ ConvexOn ℝ univ (L f) := by
  constructor
  · intro h
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    have H := h (Real.exp x) (Real.exp y) a (Real.exp_pos _) (Real.exp_pos _) ha (by linarith)
    rw [show 1-a=b by linarith,←Real.exp_mul,←Real.exp_mul,←Real.exp_add] at H
    have H' := Real.log_le_log (hf _ (Real.exp_pos _)) H
    rw [Real.log_mul (Real.rpow_pos_of_pos (hf _ (Real.exp_pos _)) _).ne' (Real.rpow_pos_of_pos (hf _ (Real.exp_pos _)) _).ne',Real.log_rpow (hf _ (Real.exp_pos _)),Real.log_rpow (hf _ (Real.exp_pos _))] at H'
    simpa [L,smul_eq_mul,mul_comm] using H'
  · intro h x y t hx hy ht ht'
    have H := h.2 (show Real.log x∈univ by trivial) (show Real.log y∈univ by trivial) ht (sub_nonneg.mpr ht') (show t+(1-t)=1 by ring)
    simp only [L,smul_eq_mul,Real.exp_log hx,Real.exp_log hy] at H
    have e : Real.exp (t*Real.log x+(1-t)*Real.log y)=x^t*y^(1-t) := by rw [Real.exp_add,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hy];congr 1 <;> rw [mul_comm]
    rw [e] at H
    apply (Real.log_le_log_iff (hf _ (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))) (mul_pos (Real.rpow_pos_of_pos (hf _ hx) _) (Real.rpow_pos_of_pos (hf _ hy) _))).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos (hf _ hx) _).ne' (Real.rpow_pos_of_pos (hf _ hy) _).ne',Real.log_rpow (hf _ hx),Real.log_rpow (hf _ hy)]
    exact H
private theorem support (g:ℝ→ℝ) (hg:ConvexOn ℝ univ g) :
    ∃ k:ℝ→ℝ,∀ x u, g u+(x-u)*k u≤g x := by
  let k (u:ℝ) := sSup {v:ℝ|∃ x<u,v=(g u-g x)/(u-x)}
  refine ⟨k,?_⟩
  intro x u
  have hb : BddAbove {v:ℝ|∃ x<u,v=(g u-g x)/(u-x)} := by
    refine ⟨(g (u+1)-g u)/(u+1-u),?_⟩
    rintro v ⟨w,hw,rfl⟩
    exact hg.slope_mono_adjacent (mem_univ w) (mem_univ _) hw (by linarith)
  have hn : Set.Nonempty {v:ℝ|∃ x<u,v=(g u-g x)/(u-x)} := ⟨_,u-1,by linarith,rfl⟩
  rcases lt_trichotomy x u with h|h|h
  · have H := le_csSup hb (show (g u-g x)/(u-x)∈{v:ℝ|∃ x<u,v=(g u-g x)/(u-x)} from ⟨x,h,rfl⟩)
    have H' := (div_le_iff₀ (sub_pos.mpr h)).mp H
    change g u-g x≤k u*(u-x) at H'
    linarith
  · subst x; simp
  · have H : k u≤(g x-g u)/(x-u) := csSup_le hn (by rintro v ⟨w,hw,rfl⟩; exact hg.slope_mono_adjacent (mem_univ w) (mem_univ _) hw h)
    have H' := (le_div_iff₀ (sub_pos.mpr h)).mp H
    linarith
theorem solution (f:ℝ→ℝ) (hf:∀ x>0,0<f x) :
    (GC f ↔ ∀ x u y:ℝ,0<x→x<u→u<y→
      (f u/f x)^(1/(Real.log u-Real.log x))≤(f y/f u)^(1/(Real.log y-Real.log u))) ∧
    (GC f ↔ ∃ a:ℝ→ℝ,(∀ u>0,0<a u) ∧ ∀ x u:ℝ,0<x→0<u→
      (a u)^(Real.log x-Real.log u)≤f x/f u) := by
  have Hlocal (x u y:ℝ) (hx:0<x) (hu:x<u) (hy:u<y) :
      (f u/f x)^(1/(Real.log u-Real.log x))≤(f y/f u)^(1/(Real.log y-Real.log u)) ↔
      (Real.log (f u)-Real.log (f x))/(Real.log u-Real.log x)≤(Real.log (f y)-Real.log (f u))/(Real.log y-Real.log u) := by
    have hu' := hx.trans hu
    have hy' := hu'.trans hy
    have h1 := div_pos (hf _ hu') (hf _ hx)
    have h2 := div_pos (hf _ hy') (hf _ hu')
    rw [←Real.log_le_log_iff (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _),Real.log_rpow h1,Real.log_rpow h2,Real.log_div (hf _ hu').ne' (hf _ hx).ne',Real.log_div (hf _ hy').ne' (hf _ hu').ne']
    simp only [one_div,mul_comm,div_eq_mul_inv,one_mul]
  constructor
  · rw [equiv f hf,convexOn_iff_slope_mono_adjacent]
    constructor
    · rintro ⟨_,h⟩ x u y hx hu hy
      apply (Hlocal x u y hx hu hy).mpr
      have H := h (mem_univ (Real.log x)) (mem_univ (Real.log y)) (Real.log_lt_log hx hu) (Real.log_lt_log (hx.trans hu) hy)
      simpa [L,Real.exp_log hx,Real.exp_log (hx.trans hu),Real.exp_log (hx.trans (hu.trans hy))] using H
    · intro h
      refine ⟨convex_univ,?_⟩
      intro x u y _ _ hu hy
      have H := (Hlocal (Real.exp x) (Real.exp u) (Real.exp y) (Real.exp_pos _) (Real.exp_lt_exp.mpr hu) (Real.exp_lt_exp.mpr hy)).mp
        (h _ _ _ (Real.exp_pos _) (Real.exp_lt_exp.mpr hu) (Real.exp_lt_exp.mpr hy))
      simpa [L] using H
  · constructor
    · intro h
      obtain ⟨k,hk⟩ := support (L f) ((equiv f hf).mp h)
      refine ⟨fun t=>Real.exp (k (Real.log t)), fun _ _=>Real.exp_pos _,?_⟩
      intro x u hx hu
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (Real.exp_pos _) _) (div_pos (hf _ hx) (hf _ hu))).mp
      rw [Real.log_rpow (Real.exp_pos _),Real.log_exp,Real.log_div (hf _ hx).ne' (hf _ hu).ne']
      have H := hk (Real.log x) (Real.log u)
      simp [L,Real.exp_log hx,Real.exp_log hu] at H
      linarith
    · rintro ⟨a,ha,h⟩
      apply (equiv f hf).mpr
      refine ⟨convex_univ,?_⟩
      intro x _ y _ r s hr hs hrs
      let u := r*x+s*y
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos (ha _ (Real.exp_pos u)) _) (h (Real.exp x) (Real.exp u) (Real.exp_pos _) (Real.exp_pos _))
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos (ha _ (Real.exp_pos u)) _) (h (Real.exp y) (Real.exp u) (Real.exp_pos _) (Real.exp_pos _))
      rw [Real.log_rpow (ha _ (Real.exp_pos u)),Real.log_exp,Real.log_exp,Real.log_div (hf _ (Real.exp_pos _)).ne' (hf _ (Real.exp_pos _)).ne'] at h1 h2
      change (x-u)*Real.log (a (Real.exp u))≤L f x-L f u at h1
      change (y-u)*Real.log (a (Real.exp u))≤L f y-L f u at h2
      have H1:=mul_le_mul_of_nonneg_left h1 hr
      have H2:=mul_le_mul_of_nonneg_left h2 hs
      have H3 : (r*(x-u)+s*(y-u))*Real.log (a (Real.exp u))=0 := by
        have e : r*(x-u)+s*(y-u)=0 := by dsimp [u]; nlinarith [congrArg (fun t:ℝ=>t*(r*x+s*y)) hrs]
        rw [e,zero_mul]
      have H4 : (r+s)*L f u=L f u := by rw [hrs,one_mul]
      change L f u≤r*L f x+s*L f y
      linarith
#print axioms solution
end LeanMathProofs.Range0751_0800.N0795
