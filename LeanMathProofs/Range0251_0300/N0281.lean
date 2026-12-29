import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace LeanMathProofs.Range0251_0300.N0281
-- Zero-based coefficients: index 0 corresponds to original f_1.
def coeff : ℕ → ℝ × ℝ × ℝ
  | 0 => (-6,10,-5)
  | n+1 => let (a,b,c) := coeff n; (2*b-a^2,b^2-2*a*c,-c^2)
def polynomial (n : ℕ) (x : ℝ) : ℝ :=
  x^3+(coeff n).1*x^2+(coeff n).2.1*x+(coeff n).2.2
private theorem initial_roots :
    ∃ r s t : ℝ, 0<r ∧ r<s ∧ s<t ∧ ∀ x : ℝ, polynomial 0 x=(x-r)*(x-s)*(x-t) := by
  -- x^3 - 6x^2 + 10x - 5 = (x-1)(x^2-5x+5).
  let k := Real.sqrt 5
  have hk : k^2=5 := Real.sq_sqrt (by norm_num)
  have hk0 : 0<k := Real.sqrt_pos.2 (by norm_num)
  have hk3 : k<3 := by nlinarith
  refine ⟨1,(5-k)/2,(5+k)/2,by norm_num,by linarith,by linarith,?_⟩
  intro x
  simp [polynomial,coeff]
  linear_combination (x-1)/4*hk
private theorem step (n : ℕ) (r s t : ℝ) (h : ∀ x, polynomial n x=(x-r)*(x-s)*(x-t)) :
    ∀ x, polynomial (n+1) x=(x-r^2)*(x-s^2)*(x-t^2) := by
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  simp only [polynomial] at h0 h1 hm
  have hc : (coeff n).2.2= -(r*s*t) := by nlinarith
  have ha : (coeff n).1= -(r+s+t) := by nlinarith
  have hb : (coeff n).2.1=r*s+r*t+s*t := by nlinarith
  intro x
  cases he : coeff n with
  | mk a bc =>
    rcases bc with ⟨b,c⟩
    simp only [he,Prod.fst,Prod.snd] at hc ha hb
    simp only [polynomial,coeff,he]
    rw [ha,hb,hc]
    ring
private theorem roots (n : ℕ) :
    ∃ r s t : ℝ, 0<r ∧ r<s ∧ s<t ∧ ∀ x : ℝ, polynomial n x=(x-r)*(x-s)*(x-t) := by
  induction n with
  | zero => exact initial_roots
  | succ n ih =>
    obtain ⟨r,s,t,hr,hs,ht,h⟩ := ih
    refine ⟨r^2,s^2,t^2,by positivity,?_,?_,step n r s t h⟩
    · nlinarith [mul_pos (show 0<s-r by linarith) (show 0<s+r by linarith)]
    · nlinarith [mul_pos (show 0<t-s by linarith) (show 0<t+s by linarith)]
theorem solution : ∃ r s t : ℝ, 0<r ∧ r<s ∧ s<t ∧
    polynomial 99 r=0 ∧ polynomial 99 s=0 ∧ polynomial 99 t=0 := by
  obtain ⟨r,s,t,hr,hs,ht,h⟩:=roots 99
  exact ⟨r,s,t,hr,hs,ht,by rw [h]; ring,by rw [h];ring,by rw [h];ring⟩
#print axioms solution
end LeanMathProofs.Range0251_0300.N0281
