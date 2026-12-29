import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace LeanMathProofs.Range1201_1250.N1201
/-! Jiang and Bencze, JMI 5 (2011), Theorem 3.1 p365. Explicit side-length
model of median, bisector and Heron squared area. -/
noncomputable def semi (a b c : ℝ) := (a+b+c)/2
noncomputable def median (a b c : ℝ) := Real.sqrt ((2*b^2+2*c^2-a^2)/4)
noncomputable def bisector (a b c : ℝ) :=
  Real.sqrt (4*b*c*(semi a b c)*(semi a b c-a)/(b+c)^2)
noncomputable def areaSq (a b c : ℝ) :=
  let s := semi a b c
  s*(s-a)*(s-b)*(s-c)
theorem theorem31 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : a<b+c) (hbc : b<a+c) (hca : c<a+b) :
    let s := semi a b c
    let p := median a b c * bisector a b c
    let u := s*(s-a)
    let v := areaSq a b c*(b-c)^2/(b+c)^2
    u≤p ∧ p≤u+v/(2*u) ∧ (p=u ↔ b=c) ∧ (p=u+v/(2*u) ↔ b=c) := by
  dsimp only
  let s := semi a b c
  let u := s*(s-a)
  let v := areaSq a b c*(b-c)^2/(b+c)^2
  let p := median a b c * bisector a b c
  change u≤p ∧ p≤u+v/(2*u) ∧ (p=u ↔ b=c) ∧ (p=u+v/(2*u) ↔ b=c)
  have hs : 0<s := by dsimp [s,semi]; linarith
  have hsa : 0<s-a := by dsimp [s,semi]; linarith
  have hsb : 0<s-b := by dsimp [s,semi]; linarith
  have hsc : 0<s-c := by dsimp [s,semi]; linarith
  have hu : 0<u := mul_pos hs hsa
  have hden : 0<b+c := by linarith
  have harea : 0<areaSq a b c := by change 0<s*(s-a)*(s-b)*(s-c); positivity
  have hv : 0≤v := by dsimp [v]; positivity
  have hm : 0≤(2*b^2+2*c^2-a^2)/4 := by
    have he : (2*b^2+2*c^2-a^2)/4 = u+(b-c)^2/4 := by dsimp [u,s,semi]; ring
    rw [he]; positivity
  have hw : 0≤4*b*c*s*(s-a)/(b+c)^2 := by positivity
  have hms := Real.sq_sqrt hm
  have hws := Real.sq_sqrt hw
  have hp : 0≤p := by dsimp [p,median,bisector]; positivity
  have hsq : p^2=u^2+v := by
    dsimp [p,median,bisector]
    change (Real.sqrt ((2*b^2+2*c^2-a^2)/4)*Real.sqrt (4*b*c*s*(s-a)/(b+c)^2))^2=_
    rw [mul_pow,hms,hws]
    dsimp [u,v,areaSq,s,semi]
    field_simp [ne_of_gt hden]
    ring
  have hvzero : v=0 ↔ b=c := by
    constructor
    · intro hh
      have hzero : areaSq a b c*(b-c)^2=0 := by
        have hh' : areaSq a b c*(b-c)^2/(b+c)^2=0 := hh
        exact (div_eq_zero_iff.mp hh').resolve_right (pow_ne_zero _ (ne_of_gt hden))
      rcases mul_eq_zero.mp hzero with h|h
      · exact (ne_of_gt harea h).elim
      · nlinarith
    · intro hh
      subst c
      dsimp [v]
      ring
  have hlow : u≤p := (sq_le_sq₀ hu.le hp).mp (by linarith only [hsq,hv])
  have hk : 0≤v/(2*u) := by positivity
  have hd : 2*u*(v/(2*u))=v := by field_simp [ne_of_gt hu]
  have husq : (u+v/(2*u))^2 = u^2+v+(v/(2*u))^2 := by nlinarith only [hd]
  have hupper : p≤u+v/(2*u) := (sq_le_sq₀ hp (add_nonneg hu.le hk)).mp (by linarith only [hsq,husq,sq_nonneg (v/(2*u))])
  refine ⟨hlow,hupper,?_,?_⟩
  · rw [← hvzero]
    constructor
    · intro h
      linarith only [hsq, congrArg (fun x : ℝ => x^2) h]
    · intro h
      exact le_antisymm ((sq_le_sq₀ hp hu.le).mp (by linarith only [hsq,h])) hlow
  · rw [← hvzero]
    constructor
    · intro h
      have hz : (v/(2*u))^2=0 := by linarith only [hsq,husq,congrArg (fun x : ℝ => x^2) h]
      have hz' : v/(2*u)=0 := by nlinarith only [hz]
      linarith only [hd, congrArg (fun x : ℝ => 2*u*x) hz']
    · intro h
      rw [h,zero_div,add_zero]
      exact le_antisymm ((sq_le_sq₀ hp hu.le).mp (by linarith only [hsq,h])) hlow
#print axioms theorem31
end LeanMathProofs.Range1201_1250.N1201
