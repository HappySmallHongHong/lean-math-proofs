import LeanMathProofs.Range0601_0650.N0622
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
/- Witkowski DOI10.7153/jmi-09-83, Cor10.1 p1090.
   Section6 convention: 0<t<1, M^{t} uses arguments contracted toward arithmetic mean. -/
namespace LeanMathProofs.Range0651_0700.N0681
open LeanMathProofs.Range0601_0650.N0622 Real
noncomputable def A (x y : ℝ) := (x+y)/2
noncomputable def contracted (m : ℝ→ℝ→ℝ) (t x y : ℝ) :=
  m (A x y-t*(x-y)/2) (A x y+t*(x-y)/2)
noncomputable def closedMean (m : ℝ→ℝ→ℝ) (t x y : ℝ) :=
  (contracted m t x y)^(1/t)* (A x y)^((t-1)/t)
private theorem Apos {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<A x y := by unfold A; positivity
private theorem contract_pos {t x y : ℝ} (ht : 0≤t) (ht1 : t≤1) (hx : 0<x) (hy : 0<y) :
    0<A x y-t*(x-y)/2 ∧ 0<A x y+t*(x-y)/2 := by
  have hA := Apos hx hy
  unfold A
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hx.le,mul_nonneg ht hy.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hy.le,mul_nonneg ht hx.le]
private theorem ratio_form {m : ℝ→ℝ→ℝ} (hm : M m) {t x y : ℝ} (ht : 0<t) (ht1 : t≤1) (hx : 0<x) (hy : 0<y) :
    closedMean m t x y = A x y*((contracted m t x y)/(A x y))^(1/t) := by
  have hA := Apos hx hy
  have H := contract_pos ht.le ht1 hx hy
  have hM : 0<contracted m t x y := (lt_min H.1 H.2).trans_le (hm.2.2 _ _ H.1 H.2).1
  unfold closedMean
  rw [div_rpow hM.le hA.le]
  have he : (t-1)/t=1-1/t := by field_simp
  rw [he,rpow_sub hA, rpow_one]
  ring
theorem solution {m : ℝ→ℝ→ℝ} (hm : M m)
    (hma : ∀ x y : ℝ,0<x→0<y→m x y≤A x y) (t : ℝ) (ht : 0<t) (ht1 : t≤1) :
    M (closedMean m t) := by
  refine ⟨?_,?_,?_⟩
  · intro x y hx hy
    have H := contract_pos ht.le ht1 hx hy
    unfold closedMean contracted
    have h1 : A y x=A x y := by unfold A; ring
    rw [h1,show A x y-t*(y-x)/2=A x y+t*(x-y)/2 by ring,
      show A x y+t*(y-x)/2=A x y-t*(x-y)/2 by ring]
    rw [hm.1 _ _ H.1 H.2]
  · intro k x y hk hx hy
    have H := contract_pos ht.le ht1 hx hy
    rw [ratio_form hm ht ht1 (mul_pos hk hx) (mul_pos hk hy),ratio_form hm ht ht1 hx hy]
    have hA : A (k*x) (k*y)=k*A x y := by unfold A; ring
    rw [hA]
    have hM : contracted m t (k*x) (k*y)=k*contracted m t x y := by
      unfold contracted
      rw [hA,show k*A x y-t*(k*x-k*y)/2=k*(A x y-t*(x-y)/2) by ring,
        show k*A x y+t*(k*x-k*y)/2=k*(A x y+t*(x-y)/2) by ring]
      exact hm.2.1 k _ _ hk H.1 H.2
    rw [hM,mul_div_mul_left _ _ hk.ne']; ring
  · intro x y hx hy
    have hA := Apos hx hy
    have H := contract_pos ht.le ht1 hx hy
    have hM : 0<contracted m t x y := (lt_min H.1 H.2).trans_le (hm.2.2 _ _ H.1 H.2).1
    have hMa : contracted m t x y≤A x y := by
      have Q := hma _ _ H.1 H.2
      unfold contracted
      convert Q using 1
      unfold A; ring
    rw [ratio_form hm ht ht1 hx hy]
    have ham : 0<min x y := lt_min hx hy
    have hmi : min x y≤A x y := by unfold A; rcases le_total x y with h|h <;> simp only [min_eq_left h,min_eq_right h] <;> linarith
    have hmx : A x y≤max x y := by unfold A; rcases le_total x y with h|h <;> simp only [max_eq_left h,max_eq_right h] <;> linarith
    have hMlow : (1-t)*A x y+t*min x y≤contracted m t x y := by
      have hh := (hm.2.2 _ _ H.1 H.2).1
      apply le_trans _ hh
      apply le_min
      · have Hx := min_le_left x y
        have Hy := min_le_right x y
        unfold A
        nlinarith [mul_le_mul_of_nonneg_left Hx ht.le,mul_le_mul_of_nonneg_left Hy ht.le]
      · have Hx := min_le_left x y
        have Hy := min_le_right x y
        unfold A
        nlinarith [mul_le_mul_of_nonneg_left Hx ht.le,mul_le_mul_of_nonneg_left Hy ht.le]
    let u := min x y/A x y
    have hu : 0<u := div_pos ham hA
    have hu1 : u≤1 := (div_le_iff₀ hA).mpr (by simpa using hmi)
    have hBern := rpow_one_add_le_one_add_mul_self (s:=u-1) (by linarith) ht.le ht1
    rw [show 1+(u-1)=u by ring] at hBern
    have he : 1+t*(u-1)=((1-t)*A x y+t*min x y)/(A x y) := by dsimp [u];field_simp [hA.ne'];ring
    rw [he] at hBern
    have hR := hBern.trans (div_le_div_of_nonneg_right hMlow hA.le)
    have hP := rpow_le_rpow (rpow_nonneg hu.le _) hR (by positivity : 0≤1/t)
    rw [←rpow_mul hu.le,show t*(1/t)=1 by field_simp,rpow_one] at hP
    have HL := mul_le_mul_of_nonneg_left hP hA.le
    have heq : A x y*u=min x y := by dsimp [u];field_simp [hA.ne']
    rw [heq] at HL
    refine ⟨HL,?_⟩
    have Hup := rpow_le_rpow (div_nonneg hM.le hA.le) (show contracted m t x y/A x y≤1 from (div_le_iff₀ hA).mpr (by simpa using hMa)) (by positivity : 0≤1/t)
    rw [one_rpow] at Hup
    exact (mul_le_mul_of_nonneg_left Hup hA.le).trans (by simpa using hmx)
#print axioms solution
end LeanMathProofs.Range0651_0700.N0681
