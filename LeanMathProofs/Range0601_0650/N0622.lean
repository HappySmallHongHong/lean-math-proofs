import Mathlib.Tactic
/- A. Witkowski, On Seiffert-like means, DOI10.7153/jmi-09-83,
   Thm2.1, Eq(8), pp1074–1075: explicit correspondence, including strict means. -/
namespace LeanMathProofs.Range0601_0650.N0622
def S (f : ℝ→ℝ) : Prop := ∀ z : ℝ,0<z→z<1→z/(1+z)≤f z ∧ f z≤z/(1-z)
def StrictS (f : ℝ→ℝ) : Prop := ∀ z : ℝ,0<z→z<1→z/(1+z)<f z ∧ f z<z/(1-z)
def M (f : ℝ→ℝ→ℝ) : Prop :=
  (∀ x y : ℝ,0<x→0<y→f x y=f y x) ∧
  (∀ k x y : ℝ,0<k→0<x→0<y→f (k*x) (k*y)=k*f x y) ∧
  (∀ x y : ℝ,0<x→0<y→min x y≤f x y ∧ f x y≤max x y)
def StrictM (f : ℝ→ℝ→ℝ) : Prop := ∀ x y : ℝ,0<x→0<y→x≠y→min x y<f x y ∧ f x y<max x y
noncomputable def F (f : ℝ→ℝ) (x y : ℝ) := if x=y then x else |x-y|/(2*f (|x-y|/(x+y)))
noncomputable def G (m : ℝ→ℝ→ℝ) (z : ℝ) := z/m (1-z) (1+z)
private theorem zrange {x y : ℝ} (hx : 0<x) (hy : 0<y) (hne : x≠y) :
    0 < |x-y|/(x+y) ∧ |x-y|/(x+y) < 1 := by
  have h : 0<x+y := by positivity
  constructor
  · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) h
  · apply (div_lt_iff₀ h).mpr
    rw [abs_lt]
    constructor <;> linarith
private theorem bounds (f : ℝ→ℝ) {x y : ℝ} (hx : 0<x) (hy : 0<y) (hlt : x<y) :
    (S f → x≤F f x y ∧ F f x y≤y) ∧
    (StrictS f → x<F f x y ∧ F f x y<y) := by
  have hne := hlt.ne
  have hr := zrange hx hy hne
  have hd : 0<y-x := sub_pos.mpr hlt
  have ht : 0<x+y := by positivity
  have hL : |x-y|/(x+y)/(1+|x-y|/(x+y))=(y-x)/(2*y) := by
    rw [abs_of_neg (sub_neg.mpr hlt)]
    rw [show 1+(-(x-y))/(x+y)=2*y/(x+y) by field_simp [ht.ne']; ring]
    field_simp [ht.ne',hy.ne']
  have hU : |x-y|/(x+y)/(1-|x-y|/(x+y))=(y-x)/(2*x) := by
    rw [abs_of_neg (sub_neg.mpr hlt)]
    rw [show 1-(-(x-y))/(x+y)=2*x/(x+y) by field_simp [ht.ne']; ring]
    field_simp [ht.ne',hx.ne']
  have hF : F f x y=(y-x)/(2*f (|x-y|/(x+y))) := by
    unfold F
    rw [if_neg hne,abs_of_neg (sub_neg.mpr hlt)]
    rw [show -(x-y)=y-x by ring]
  constructor
  · intro hf
    obtain ⟨h1,h2⟩ := hf _ hr.1 hr.2
    rw [hL] at h1
    rw [hU] at h2
    have hf0 := (div_pos hd (by positivity : 0<2*y)).trans_le h1
    rw [hF]
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith [(le_div_iff₀ (by positivity : 0<2*x)).mp h2]),
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_le_iff₀ (by positivity : 0<2*y)).mp h1])⟩
  · intro hf
    obtain ⟨h1,h2⟩ := hf _ hr.1 hr.2
    rw [hL] at h1
    rw [hU] at h2
    have hf0 := (div_pos hd (by positivity : 0<2*y)).trans h1
    rw [hF]
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by nlinarith [(lt_div_iff₀ (by positivity : 0<2*x)).mp h2]),
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ (by positivity : 0<2*y)).mp h1])⟩
theorem Fsym (f : ℝ→ℝ) (x y : ℝ) : F f x y=F f y x := by
  unfold F
  by_cases e : x=y
  · simp [e]
  · rw [if_neg e,if_neg (Ne.symm e),abs_sub_comm x y,add_comm x y]
theorem forward {f : ℝ→ℝ} (hf : S f) : M (F f) ∧ (StrictS f→StrictM (F f)) := by
  refine ⟨⟨fun x y _ _=>Fsym f x y,?_,?_⟩,?_⟩
  · intro k x y hk hx hy
    unfold F
    by_cases e : x=y
    · simp [e]
    · have hne : k*x≠k*y := by intro h; exact e (mul_left_cancel₀ hk.ne' h)
      rw [if_neg e,if_neg hne,←mul_sub,abs_mul,abs_of_pos hk,←mul_add,mul_div_mul_left _ _ hk.ne']
      ring
  · intro x y hx hy
    rcases lt_trichotomy x y with h|h|h
    · simpa [min_eq_left h.le,max_eq_right h.le] using (bounds f hx hy h).1 hf
    · simp [h,F]
    · rw [Fsym f x y,min_eq_right h.le,max_eq_left h.le]
      exact (bounds f hy hx h).1 hf
  · intro hs x y hx hy hne
    rcases lt_or_gt_of_ne hne with h|h
    · simpa [min_eq_left h.le,max_eq_right h.le] using (bounds f hx hy h).2 hs
    · rw [Fsym f x y,min_eq_right h.le,max_eq_left h.le]
      exact (bounds f hy hx h).2 hs
theorem backward {m : ℝ→ℝ→ℝ} (hm : M m) : S (G m) ∧ (StrictM m→StrictS (G m)) := by
  constructor
  · intro z hz hz1
    have hp : 0<1-z := by linarith
    have hq : 0<1+z := by positivity
    have H := hm.2.2 _ _ hp hq
    have hle : 1-z≤1+z := by linarith
    rw [min_eq_left hle,max_eq_right hle] at H
    unfold G
    exact ⟨div_le_div_of_nonneg_left hz.le (hp.trans_le H.1) H.2,div_le_div_of_nonneg_left hz.le hp H.1⟩
  · intro hs z hz hz1
    have hp : 0<1-z := by linarith
    have hq : 0<1+z := by positivity
    have hlt : 1-z<1+z := by linarith
    have H := hs _ _ hp hq hlt.ne
    rw [min_eq_left hlt.le,max_eq_right hlt.le] at H
    unfold G
    exact ⟨div_lt_div_of_pos_left hz (hp.trans H.1) H.2,div_lt_div_of_pos_left hz hp H.1⟩
theorem inverse_left {f : ℝ→ℝ} (hf : S f) (z : ℝ) (hz : 0<z) (hz1 : z<1) :
    G (F f) z=f z := by
  have hn : 1-z≠1+z := by linarith
  have hf0 := (div_pos hz (by positivity : 0<1+z)).trans_le (hf z hz hz1).1
  unfold F G
  dsimp only
  rw [if_neg hn,abs_of_neg (show 1-z-(1+z)<0 by linarith),
    show -(1-z-(1+z))/(1-z+(1+z))=z by ring]
  field_simp [hz.ne',hf0.ne']; ring
theorem inverse_right {m : ℝ→ℝ→ℝ} (hm : M m) (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    F (G m) x y=m x y := by
  by_cases e : x=y
  · rw [e]
    simpa [F] using le_antisymm (by simpa using (hm.2.2 y y hy hy).1) (by simpa using (hm.2.2 y y hy hy).2)
  have H (x y : ℝ) (hx : 0<x) (hy : 0<y) (hlt : x<y) : F (G m) x y=m x y := by
    let z := (y-x)/(x+y)
    let k := (x+y)/2
    have hk : 0<k := by dsimp [k]; positivity
    have hz : 0<z := by dsimp [z]; exact div_pos (sub_pos.mpr hlt) (by positivity)
    have hz1 : z<1 := by dsimp [z]; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have h1 : k*(1-z)=x := by dsimp [k,z]; field_simp [show x+y≠0 by positivity]; ring
    have h2 : k*(1+z)=y := by dsimp [k,z]; field_simp [show x+y≠0 by positivity]; ring
    have Hm := hm.2.1 k (1-z) (1+z) hk (by linarith) (by positivity)
    rw [h1,h2] at Hm
    have hmp : 0<m (1-z) (1+z) := by
      have Q := (hm.2.2 (1-z) (1+z) (by linarith) (by positivity)).1
      rw [min_eq_left (by linarith)] at Q
      linarith
    unfold F G
    rw [if_neg hlt.ne,abs_of_neg (sub_neg.mpr hlt)]
    have hEq : -(x-y)/(x+y)=z := by dsimp [z]; ring
    rw [hEq,Hm]
    dsimp [k,z]
    field_simp [hmp.ne',show x+y≠0 by positivity,sub_ne_zero.mpr hlt.ne.symm]
    ring
  rcases lt_or_gt_of_ne e with h|h
  · exact H x y hx hy h
  · rw [Fsym (G m) x y,hm.1 x y hx hy]; exact H y x hy hx h
-- These inverse laws give the source bijection on the functions' indicated domains.
theorem solution :
    (∀ f,S f→M (F f) ∧ (StrictS f→StrictM (F f)) ∧
      (∀ z,0<z→z<1→G (F f) z=f z)) ∧
    (∀ m,M m→S (G m) ∧ (StrictM m→StrictS (G m)) ∧
      (∀ x y,0<x→0<y→F (G m) x y=m x y)) :=
  ⟨fun _ hf=>⟨(forward hf).1,(forward hf).2,inverse_left hf⟩,
   fun _ hm=>⟨(backward hm).1,(backward hm).2,inverse_right hm⟩⟩
#print axioms solution
end LeanMathProofs.Range0601_0650.N0622
