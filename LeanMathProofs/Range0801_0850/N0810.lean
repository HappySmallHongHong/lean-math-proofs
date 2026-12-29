import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! COMC 2015 B3, p.3 https://cms.math.ca/wp-content/uploads/2024/06/comc2015-official-solutions-en.pdf#page=3 -/
namespace LeanMathProofs.Range0801_0850.N0810
noncomputable def step (x : ℝ) : ℝ := 4*Real.sqrt x
def Valid (S : ℕ → ℝ) : Prop :=
  0<S 0 ∧ S 0+S 2=2*S 1 ∧ ∀ n, S (n+1)=step (S n)
private theorem step_pos (x : ℝ) (hx : 0<x) : 0<step x := by
  unfold step
  positivity
private theorem squareStep (x : ℝ) (hx : 0≤x) : (step x)^2=16*x := by
  unfold step
  nlinarith [Real.sq_sqrt hx]
private theorem triple (a b c : ℝ) (_ha : 0<a) (_hb : 0<b) (hc : 0<c)
    (h1 : b^2=16*a) (h2 : c^2=16*b) (h3 : a+c=2*b) :
    c=16 ∨ c=8*Real.sqrt 5-8 := by
  have e : (c-16)*(c^2+16*c-256)=0 := by
    have hh : c^4+4096*c=512*c^2 := by
      calc
        c^4+4096*c = 256*b^2+4096*c := by rw [show c^4=(c^2)^2 by ring,h2]; ring
        _ = 512*c^2 := by nlinarith
    have ee : c*( (c-16)*(c^2+16*c-256))=0 := by nlinarith only [hh]
    exact (mul_eq_zero.mp ee).resolve_left hc.ne'
  rcases mul_eq_zero.mp e with h|h
  · left; linarith
  · right
    have hsq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
    have hz : 0≤Real.sqrt 5 := Real.sqrt_nonneg _
    have he : (c+8-8*Real.sqrt 5)*(c+8+8*Real.sqrt 5)=0 := by nlinarith
    have hh : 0<c+8+8*Real.sqrt 5 := by positivity
    have hh' := (mul_eq_zero.mp he).resolve_right hh.ne'
    linarith
private noncomputable def seq (a : ℝ) : ℕ → ℝ := Nat.rec a (fun _ x => step x)
private theorem step_of_square (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (h : y^2=16*x) : step x=y := by
  have hs := squareStep x hx
  have hpos : 0≤step x := by unfold step; positivity
  nlinarith [sq_nonneg (step x-y)]
theorem classification (z : ℝ) : (∃ S : ℕ → ℝ, Valid S ∧ S 2=z) ↔
    z=16 ∨ z=8*Real.sqrt 5-8 := by
  constructor
  · rintro ⟨S,⟨h0,hap,hs⟩,rfl⟩
    have h1 : 0<S 1 := by rw [hs 0]; exact step_pos _ h0
    have h2 : 0<S 2 := by rw [hs 1]; exact step_pos _ h1
    apply triple (S 0) (S 1) (S 2) h0 h1 h2 _ _ hap
    · rw [hs 0]; exact squareStep _ h0.le
    · rw [hs 1]; exact squareStep _ h1.le
  · rintro (rfl|rfl)
    · refine ⟨fun _ => 16,⟨by norm_num,by norm_num,?_⟩,rfl⟩
      intro n
      norm_num [step]
    · let c := 8*Real.sqrt 5-8
      let b := c^2/16
      let a := b^2/16
      have hc : 0<c := by
        dsimp [c]
        have hh := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
        have hp := Real.sqrt_nonneg (5:ℝ)
        nlinarith
      have hb : 0<b := by dsimp [b]; positivity
      have ha : 0<a := by dsimp [a]; positivity
      have e1 : step a=b := step_of_square a b ha.le hb.le (by dsimp [a]; ring)
      have e2 : step b=c := step_of_square b c hb.le hc.le (by dsimp [b]; ring)
      have hap : a+c=2*b := by
        have hsq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
        dsimp [a,b,c]
        ring_nf
        nlinarith [congrArg (fun t : ℝ => t*Real.sqrt 5) hsq,congrArg (fun t : ℝ => t^2) hsq]
      refine ⟨seq a,⟨ha,?_,fun _ => rfl⟩,?_⟩
      · change a+step (step a)=2*step a
        rw [e1,e2]
        exact hap
      · change step (step a)=c
        rw [e1,e2]
#print axioms classification
end LeanMathProofs.Range0801_0850.N0810
