import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic

/-! Harmancı, Chen, Özcan, Strongly nil *-clean rings, J. Algebra Comb.
Discrete Appl. 4(2) (2017), 155–164, Definition 3.1 and Corollary 3.4.
https://dergipark.org.tr/en/download/article-file/267247#page=6
Every *-Boolean-like ring is commutative. A constructive idempotent polynomial
makes the proof independent of the paper's intermediate structure theorems. -/
namespace LeanMathProofs.Range1101_1150.N1129
variable {R : Type*} [Ring R] [StarRing R]

def StarBooleanLike : Prop :=
  (∀ e : R, e*e=e → star e=e) ∧
  (∀ a b : R, (a-a*a)*(b-b*b)=0)

theorem central_idempotents (h : StarBooleanLike (R := R)) {e : R}
    (he : e*e=e) (a : R) : e*a=a*e := by
  have hs := h.1 e he
  let p := e*a*(1-e)
  have hpe : p*e=0 := by dsimp [p]; calc
    _ = e*a*(e-e*e) := by noncomm_ring
    _ = 0 := by rw [he,sub_self,mul_zero]
  have hep : e*p=p := by dsimp [p]; calc
    _ = (e*e)*a*(1-e) := by noncomm_ring
    _ = _ := by rw [he]
  have hpp : p*p=0 := by dsimp [p]; calc
    _ = e*a*(e-e*e)*a*(1-e) := by noncomm_ring
    _ = 0 := by rw [he,sub_self,mul_zero,zero_mul,zero_mul]
  have hi : (e+p)*(e+p)=e+p := by rw [add_mul,mul_add,mul_add,he,hep,hpe,hpp]; simp
  have hps : star p=p := by
    have := h.1 (e+p) hi
    rw [star_add,hs] at this
    exact add_left_cancel this
  have hp : p=0 := by
    have H := congrArg star hpe
    rw [star_mul,hs,hps,star_zero,hep] at H
    exact H
  have hleft : e*a=e*a*e := by
    dsimp [p] at hp
    rw [mul_sub,mul_one] at hp
    exact sub_eq_zero.mp hp
  have hright : a*e=e*a*e := by
    have H := congrArg star (show e*star a=e*star a*e from by
      have p' : e*star a*(1-e)=0 := by
        have hi' : (e+e*star a*(1-e))*(e+e*star a*(1-e))=e+e*star a*(1-e) := by
          calc
            _ = e*e + e*e*star a*(1-e) + e*star a*(e-e*e) + e*star a*(e-e*e)*star a*(1-e) := by noncomm_ring
            _ = _ := by rw [he,sub_self]; simp
        have H := h.1 _ hi'
        rw [star_add,hs] at H
        have Hp := add_left_cancel H
        have H0 : (e*star a*(1-e))*e=0 := by
          calc
            _ = e*star a*(e-e*e) := by noncomm_ring
            _ = 0 := by rw [he,sub_self,mul_zero]
        have t := congrArg star H0
        rw [star_mul, hs,Hp,star_zero] at t
        calc
          _ = (e*e)*star a*(1-e) := by rw [he]
          _ = _ := by simpa only [mul_assoc] using t
      rw [mul_sub,mul_one] at p'
      exact sub_eq_zero.mp p')
    simp only [star_mul,hs,star_star] at H
    simpa [mul_assoc] using H
  rw [hleft,hright]

theorem commutative (h : StarBooleanLike (R := R)) (a b : R) : a*b=b*a := by
  let e := a*a + a*a - a*a*a + a*a - a*a*a
  let f := b*b + b*b - b*b*b + b*b - b*b*b
  have ha := h.2 a a
  have hb := h.2 b b
  have he : e*e=e := by
    dsimp [e]
    apply sub_eq_zero.mp
    calc
      _ = (4*a*a - 4*a - 3)*((a-a*a)*(a-a*a)) := by noncomm_ring
      _ = 0 := by rw [ha,mul_zero]
  have hf : f*f=f := by
    dsimp [f]
    apply sub_eq_zero.mp
    calc
      _ = (4*b*b - 4*b - 3)*((b-b*b)*(b-b*b)) := by noncomm_ring
      _ = 0 := by rw [hb,mul_zero]
  have hn : (a-e)*(b-f)=0 := by
    dsimp [e,f]
    calc
      _ = (1-2*a)*(a-a*a)*(b-b*b)*(1-2*b) := by noncomm_ring
      _ = 0 := by rw [mul_assoc (1-2*a),h.2 a b,mul_zero,zero_mul]
  have hm : (b-f)*(a-e)=0 := by
    dsimp [e,f]
    calc
      _ = (1-2*b)*(b-b*b)*(a-a*a)*(1-2*a) := by noncomm_ring
      _ = 0 := by rw [mul_assoc (1-2*b),h.2 b a,mul_zero,zero_mul]
  have hea := central_idempotents h he b
  have hfb := central_idempotents h hf a
  have hef := central_idempotents h he f
  calc
    a*b = (a-e)*(b-f)+a*f+e*b-e*f := by noncomm_ring
    _ = (b-f)*(a-e)+f*a+b*e-f*e := by rw [hn,hm,hea,hfb,hef]
    _ = b*a := by noncomm_ring

#print axioms central_idempotents
#print axioms commutative
end LeanMathProofs.Range1101_1150.N1129
