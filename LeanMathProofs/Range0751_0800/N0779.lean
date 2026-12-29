import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic
/- A. R. Goswami and Zs. Páles, JMI 17 (2023), Theorem 3.1,
   pp.464–465, https://files.ele-math.com/articles/jmi-17-31.pdf#page=6.
   All four characterizations of Φ-convexity. Interval openness is expressed
   through the availability of points on both sides of each member. -/
namespace LeanMathProofs.Range0751_0800.N0779
open Set Finset
open scoped BigOperators
def AC (I:Set ℝ) (f φ:ℝ→ℝ) := ∀ x∈I,∀ y∈I,∀ t:ℝ,0≤t→t≤1→
    f (t*x+(1-t)*y)≤t*(f x+φ ((1-t)*|x-y|))+(1-t)*(f y+φ (t*|x-y|))
def Slope (I:Set ℝ) (f φ:ℝ→ℝ) := ∀ x∈I,∀ u∈I,∀ y∈I,x<u→u<y→
    (f u-f x-φ (u-x))/(u-x)≤(f y-f u+φ (y-u))/(y-u)
def Support (I:Set ℝ) (f φ:ℝ→ℝ) := ∃ k:ℝ→ℝ,∀ x∈I,∀ u∈I,
    f u+(x-u)*k u≤f x+φ |u-x|
def Jensen (I:Set ℝ) (f φ:ℝ→ℝ) := ∀ (n:ℕ) (x w:Fin n→ℝ), (∀ i,x i∈I)→
    (∀ i,0≤w i)→(∑ i,w i)=1→
    f (∑ i,w i*x i)≤∑ i,w i*(f (x i)+φ |(∑ j,w j*x j)-x i|)
theorem solution (I:Set ℝ) (hI:Convex ℝ I)
    (hopen:∀ u∈I,(∃ x∈I,x<u)∧(∃ y∈I,u<y)) (f φ:ℝ→ℝ) (hφ:0≤φ 0) :
    (AC I f φ ↔ Slope I f φ) ∧ (AC I f φ ↔ Support I f φ) ∧ (AC I f φ ↔ Jensen I f φ) := by
  have h1 : AC I f φ → Slope I f φ := by
    intro h x hx u _hu y hy hxu huy
    let t := (y-u)/(y-x)
    have hd : 0<y-x := sub_pos.mpr (hxu.trans huy)
    have ht : 0≤t := div_nonneg (by linarith) hd.le
    have ht' : t≤1 := (div_le_iff₀ hd).mpr (by simp; linarith)
    have e1 : t*x+(1-t)*y=u := by dsimp [t];field_simp [hd.ne'];ring
    have e2 : (1-t)*|x-y|=u-x := by rw [abs_of_neg (sub_neg.mpr (hxu.trans huy))];dsimp [t];field_simp [hd.ne']
    have e3 : t*|x-y|=y-u := by rw [abs_of_neg (sub_neg.mpr (hxu.trans huy))];dsimp [t];field_simp [hd.ne']
    have H := h x hx y hy t ht ht'
    rw [e1,e2,e3] at H
    have H' := mul_le_mul_of_nonneg_right H hd.le
    apply (div_le_div_iff₀ (sub_pos.mpr hxu) (sub_pos.mpr huy)).mpr
    dsimp [t] at H'
    have E : (((y-u)/(y-x))*(f x+φ (u-x))+(1-(y-u)/(y-x))*(f y+φ (y-u)))*(y-x)
        = (y-u)*(f x+φ (u-x))+(u-x)*(f y+φ (y-u)) := by field_simp [hd.ne']
    rw [E] at H'
    nlinarith
  have h2 : Slope I f φ → Support I f φ := by
    intro h
    let k (u:ℝ) := sSup {v:ℝ|∃ x∈I,x<u∧v=(f u-f x-φ (u-x))/(u-x)}
    refine ⟨k,?_⟩
    intro x hx u hu
    obtain ⟨⟨l,hl,hlu⟩,⟨r,hr,hur⟩⟩ := hopen u hu
    have hb : BddAbove {v:ℝ|∃ x∈I,x<u∧v=(f u-f x-φ (u-x))/(u-x)} := by
      refine ⟨(f r-f u+φ (r-u))/(r-u),?_⟩
      rintro v ⟨z,hz,hzu,rfl⟩
      exact h z hz u hu r hr hzu hur
    have hn : Set.Nonempty {v:ℝ|∃ x∈I,x<u∧v=(f u-f x-φ (u-x))/(u-x)} := ⟨_,l,hl,hlu,rfl⟩
    rcases lt_trichotomy x u with H|H|H
    · have hL := le_csSup hb (show (f u-f x-φ (u-x))/(u-x)∈{v:ℝ|∃ x∈I,x<u∧v=(f u-f x-φ (u-x))/(u-x)} from ⟨x,hx,H,rfl⟩)
      have hL' := (div_le_iff₀ (sub_pos.mpr H)).mp hL
      change f u-f x-φ (u-x)≤k u*(u-x) at hL'
      rw [abs_of_pos (sub_pos.mpr H)]
      linarith
    · subst x; simp; linarith
    · have hR : k u≤(f x-f u+φ (x-u))/(x-u) := csSup_le hn (by rintro v ⟨z,hz,hzu,rfl⟩; exact h z hz u hu x hx hzu H)
      have hR' := (le_div_iff₀ (sub_pos.mpr H)).mp hR
      rw [abs_of_neg (sub_neg.mpr H),neg_sub]
      linarith
  have h3 : Support I f φ → Jensen I f φ := by
    rintro ⟨k,hk⟩ n x w hx hw hs
    let u := ∑ i,w i*x i
    have hu : u∈I := by
      simpa [u,smul_eq_mul] using hI.sum_mem (t:=univ) (w:=w) (z:=x) (fun i _=>hw i) hs (fun i _=>hx i)
    have H := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (hk (x i) (hx i) u hu) (hw i))
    have E : (∑ i,w i*(f u+(x i-u)*k u))=f u := by
      calc
        _ = ∑ i,(w i*f u+(w i*x i-w i*u)*k u) := by apply sum_congr rfl; intro i _;ring
        _ = _ := by rw [sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib,←sum_mul,hs,one_mul,one_mul]; change f u+(u-u)*k u=f u;ring
    rw [E] at H
    exact H
  have h4 : Jensen I f φ → AC I f φ := by
    intro h x hx y hy t ht ht'
    let a : Fin 2→ℝ := ![x,y]
    let w : Fin 2→ℝ := ![t,1-t]
    have ha : ∀ i,a i∈I := by intro i;fin_cases i <;> simp [a,hx,hy]
    have hw : ∀ i,0≤w i := by intro i;fin_cases i <;> simp [w,ht,sub_nonneg.mpr ht']
    have hs : ∑ i,w i=1 := by simp [Fin.sum_univ_two,w]
    have H := h 2 a w ha hw hs
    simp only [Fin.sum_univ_two,a,w,Matrix.cons_val_zero,Matrix.cons_val_one] at H
    have e1 : |t*x+(1-t)*y-x|=(1-t)*|x-y| := by
      rw [show t*x+(1-t)*y-x=-(1-t)*(x-y) by ring,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr ht')]
    have e2 : |t*x+(1-t)*y-y|=t*|x-y| := by rw [show t*x+(1-t)*y-y=t*(x-y) by ring,abs_mul,abs_of_nonneg ht]
    rw [e1,e2] at H
    exact H
  exact ⟨⟨h1,fun h=>h4 (h3 (h2 h))⟩,⟨fun h=>h2 (h1 h),fun h=>h4 (h3 h)⟩,⟨fun h=>h3 (h2 (h1 h)),h4⟩⟩
#print axioms solution
end LeanMathProofs.Range0751_0800.N0779
