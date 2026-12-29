import LeanMathProofs.Range0601_0650.N0622
import Mathlib.Tactic
/- Witkowski DOI10.7153/jmi-09-83, Thm5.1 p1080:
   Schur-convexity and Schur-concavity of homogeneous symmetric means. -/
namespace LeanMathProofs.Range0651_0700.N0682
open LeanMathProofs.Range0601_0650.N0622 Set
def SchurConvex (m : ℝ→ℝ→ℝ) : Prop :=
  ∀ a b c d : ℝ,0<a→0<b→0<c→0<d→a+b=c+d→max a b≤max c d→m a b≤m c d
def SchurConcave (m : ℝ→ℝ→ℝ) : Prop :=
  ∀ a b c d : ℝ,0<a→0<b→0<c→0<d→a+b=c+d→max a b≤max c d→m c d≤m a b
private theorem posm {m : ℝ→ℝ→ℝ} (hm : M m) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0<m a b := (lt_min ha hb).trans_le (hm.2.2 a b ha hb).1
private theorem Gdiv {m : ℝ→ℝ→ℝ} (hm : M m) {z : ℝ} (hz : z∈Ioo 0 1) :
    G m z/z=1/m (1-z) (1+z) := by
  have h := posm hm (show 0<1-z by linarith [hz.2]) (show 0<1+z by linarith [hz.1])
  unfold G
  field_simp [hz.1.ne',h.ne']; ring
private theorem reduction {m : ℝ→ℝ→ℝ} (hm : M m) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    m a b=((a+b)/2)*m (1-|a-b|/(a+b)) (1+|a-b|/(a+b)) := by
  have hp : 0<a+b := by positivity
  have hr : |a-b|<a+b := by rw [abs_lt]; constructor <;> linarith
  have hz : |a-b|/(a+b)<1 := (div_lt_iff₀ hp).mpr (by simpa using hr)
  have h1 : 0<1-|a-b|/(a+b) := by linarith
  have h2 : 0<1+|a-b|/(a+b) := by positivity
  have H := hm.2.1 ((a+b)/2) _ _ (by positivity) h1 h2
  by_cases hab : a≤b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at H ⊢
    rw [show (a+b)/2*(1- -(a-b)/(a+b))=a by field_simp [hp.ne'];ring,
      show (a+b)/2*(1+ -(a-b)/(a+b))=b by field_simp [hp.ne'];ring] at H
    exact H
  · have hba : b≤a := le_of_not_ge hab
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at H ⊢
    rw [show (a+b)/2*(1-(a-b)/(a+b))=b by field_simp [hp.ne'];ring,
      show (a+b)/2*(1+(a-b)/(a+b))=a by field_simp [hp.ne'];ring] at H
    exact (hm.1 a b ha hb).trans H
private theorem normorder {a b c d : ℝ} (_ha : 0<a) (_hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hs : a+b=c+d) (hmax : max a b≤max c d) :
    |a-b|/(a+b)≤|c-d|/(c+d) := by
  have H (u v : ℝ) : |u-v|=2*max u v-(u+v) := by
    rcases le_total u v with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h]; ring
  rw [hs,H,H]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith
private theorem edge {m : ℝ→ℝ→ℝ} (hm : M m) (z : ℝ) (hz : z∈Ioo 0 1) :
    m (1-z) (1+z) = 1/(G m z/z) := by
  rw [Gdiv hm hz,one_div_one_div]
-- Zero spread is included by the mean's internality and the monotonic
-- extension at zero, derived from the Seiffert estimates.
private theorem boundary {m : ℝ→ℝ→ℝ} (hm : M m) (hmono : MonotoneOn (fun z=>m (1-z) (1+z)) (Ioo 0 1))
    {z : ℝ} (hz : z∈Ioo 0 1) : 1≤m (1-z) (1+z) := by
  by_contra! hbad
  let t := min (z/2) ((1-m (1-z) (1+z))/2)
  have ht : 0<t := lt_min (by linarith [hz.1]) (by linarith)
  have htz : t≤z := (min_le_left _ _).trans (by linarith [hz.1])
  have ht1 : t<1 := htz.trans_lt hz.2
  have hb := hmono ⟨ht,ht1⟩ hz htz
  have h := (hm.2.2 (1-t) (1+t) (by linarith) (by linarith)).1
  rw [min_eq_left (by linarith)] at h
  have hT := min_le_right (z/2) ((1-m (1-z) (1+z))/2)
  linarith
private theorem boundary' {m : ℝ→ℝ→ℝ} (hm : M m) (hmono : AntitoneOn (fun z=>m (1-z) (1+z)) (Ioo 0 1))
    {z : ℝ} (hz : z∈Ioo 0 1) : m (1-z) (1+z)≤1 := by
  by_contra! hbad
  let t := min (z/2) ((m (1-z) (1+z)-1)/2)
  have ht : 0<t := lt_min (by linarith [hz.1]) (by linarith)
  have htz : t≤z := (min_le_left _ _).trans (by linarith [hz.1])
  have hb := hmono ⟨ht,htz.trans_lt hz.2⟩ hz htz
  have h := (hm.2.2 (1-t) (1+t) (by linarith [htz,hz.2]) (by linarith)).2
  rw [max_eq_right (by linarith)] at h
  have hT := min_le_right (z/2) ((m (1-z) (1+z)-1)/2)
  linarith
theorem solution {m : ℝ→ℝ→ℝ} (hm : M m) :
    (SchurConvex m ↔ AntitoneOn (fun z=>G m z/z) (Ioo 0 1)) ∧
    (SchurConcave m ↔ MonotoneOn (fun z=>G m z/z) (Ioo 0 1)) := by
  have H1 : SchurConvex m ↔ MonotoneOn (fun z=>m (1-z) (1+z)) (Ioo 0 1) := by
    constructor
    · intro hs x hx y hy hxy
      exact hs _ _ _ _ (by linarith [hx.2]) (by linarith [hx.1]) (by linarith [hy.2]) (by linarith [hy.1])
        (by ring) (by rw [max_eq_right (by linarith [hx.1]),max_eq_right (by linarith [hy.1])]; linarith)
    · intro hs a b c d ha hb hc hd hsum hmax
      let z := |a-b|/(a+b)
      let w := |c-d|/(c+d)
      have hzw : z≤w := normorder ha hb hc hd hsum hmax
      have hzn : 0≤z := by positivity
      have hwn : 0≤w := by positivity
      have hz1 : z<1 := (div_lt_iff₀ (by positivity : 0<a+b)).mpr (by rw [abs_lt]; constructor <;> linarith)
      have hw1 : w<1 := (div_lt_iff₀ (by positivity : 0<c+d)).mpr (by rw [abs_lt]; constructor <;> linarith)
      have hm0 : m 1 1=1 := by have hh := hm.2.2 1 1 (by norm_num) (by norm_num); simp only [min_self,max_self] at hh; exact le_antisymm hh.2 hh.1
      have hM : m (1-z) (1+z)≤m (1-w) (1+w) := by
        by_cases ez : z=0
        · rw [ez]; norm_num; rw [hm0]
          by_cases ew : w=0
          · simp [ew,hm0]
          · exact boundary hm hs ⟨lt_of_le_of_ne hwn (Ne.symm ew),hw1⟩
        · exact hs ⟨lt_of_le_of_ne hzn (Ne.symm ez),hz1⟩ ⟨(lt_of_le_of_ne hzn (Ne.symm ez)).trans_le hzw,hw1⟩ hzw
      rw [reduction hm ha hb,reduction hm hc hd]
      change (a+b)/2 * m (1-z) (1+z) ≤ (c+d)/2*m (1-w) (1+w)
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hM (by positivity)
  have H2 : SchurConcave m ↔ AntitoneOn (fun z=>m (1-z) (1+z)) (Ioo 0 1) := by
    constructor
    · intro hs x hx y hy hxy
      exact hs _ _ _ _ (by linarith [hx.2]) (by linarith [hx.1]) (by linarith [hy.2]) (by linarith [hy.1])
        (by ring) (by rw [max_eq_right (by linarith [hx.1]),max_eq_right (by linarith [hy.1])]; linarith)
    · intro hs a b c d ha hb hc hd hsum hmax
      let z := |a-b|/(a+b)
      let w := |c-d|/(c+d)
      have hzw : z≤w := normorder ha hb hc hd hsum hmax
      have hzn : 0≤z := by positivity
      have hwn : 0≤w := by positivity
      have hz1 : z<1 := (div_lt_iff₀ (by positivity : 0<a+b)).mpr (by rw [abs_lt]; constructor <;> linarith)
      have hw1 : w<1 := (div_lt_iff₀ (by positivity : 0<c+d)).mpr (by rw [abs_lt]; constructor <;> linarith)
      have hm0 : m 1 1=1 := by have hh := hm.2.2 1 1 (by norm_num) (by norm_num); simp only [min_self,max_self] at hh; exact le_antisymm hh.2 hh.1
      have hM : m (1-w) (1+w)≤m (1-z) (1+z) := by
        by_cases ez : z=0
        · rw [ez]; norm_num; rw [hm0]
          by_cases ew : w=0
          · simp [ew,hm0]
          · exact boundary' hm hs ⟨lt_of_le_of_ne hwn (Ne.symm ew),hw1⟩
        · exact hs ⟨lt_of_le_of_ne hzn (Ne.symm ez),hz1⟩ ⟨(lt_of_le_of_ne hzn (Ne.symm ez)).trans_le hzw,hw1⟩ hzw
      rw [reduction hm ha hb,reduction hm hc hd]
      change (c+d)/2*m (1-w) (1+w) ≤ (a+b)/2*m (1-z) (1+z)
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hpos (z : ℝ) (hz : z∈Ioo 0 1) : 0<m (1-z) (1+z) :=
    posm hm (by linarith [hz.2]) (by linarith [hz.1])
  refine ⟨H1.trans ?_,H2.trans ?_⟩
  · constructor
    · intro h x hx y hy hxy
      dsimp only
      rw [Gdiv hm hx,Gdiv hm hy]
      exact (one_div_le_one_div_of_le (hpos x hx) (h hx hy hxy))
    · intro h x hx y hy hxy
      have H := h hx hy hxy
      dsimp only at H
      rw [Gdiv hm hx,Gdiv hm hy] at H
      exact (one_div_le_one_div (hpos y hy) (hpos x hx)).mp H
  · constructor
    · intro h x hx y hy hxy
      dsimp only
      rw [Gdiv hm hx,Gdiv hm hy]
      exact one_div_le_one_div_of_le (hpos y hy) (h hx hy hxy)
    · intro h x hx y hy hxy
      have H := h hx hy hxy
      dsimp only at H
      rw [Gdiv hm hx,Gdiv hm hy] at H
      exact (one_div_le_one_div (hpos x hx) (hpos y hy)).mp H
#print axioms solution
end LeanMathProofs.Range0651_0700.N0682
