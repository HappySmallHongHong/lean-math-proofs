import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt
/-! Xu, Sun, Chen (2026), New Shafer-Fink type inequalities for inverse trigonometric,
inverse hyperbolic and arc lemniscate functions, Lemma 3 (15)–(17).
https://doiserbia.nb.rs/img/doi/1452-8630/2026%20OnLine-First/1452-86302600010X.pdf#page=2
-/
namespace LeanMathProofs.Range0201_0250.N0201
private theorem interval0 (t : ℝ) (hl : 0≤t) (hh : t≤(1/2:ℝ)) :
    0<17920*t^4-97120*t^3+159000*t^2-103500*t+23625 := by
  have hL : 0≤t-0 := by linarith
  have hH : 0≤(1/2:ℝ)-t := by linarith
  have he : ((1/2:ℝ))^4*(17920*t^4-97120*t^3+159000*t^2-103500*t+23625) =
      23625*((1/2:ℝ)-t)^4*(t-0)^0+42750*((1/2:ℝ)-t)^3*(t-0)^1+26250*((1/2:ℝ)-t)^2*(t-0)^2+6610*((1/2:ℝ)-t)^1*(t-0)^3+605*((1/2:ℝ)-t)^0*(t-0)^4 := by ring
  have hp : 0<23625*((1/2:ℝ)-t)^4*(t-0)^0+42750*((1/2:ℝ)-t)^3*(t-0)^1+26250*((1/2:ℝ)-t)^2*(t-0)^2+6610*((1/2:ℝ)-t)^1*(t-0)^3+605*((1/2:ℝ)-t)^0*(t-0)^4 := by
    by_cases h : t<(1/2:ℝ)
    · have hpos : 0<(1/2:ℝ)-t := by linarith
      positivity
    · have hpos : 0<t-0 := by linarith
      positivity
  have hscale : 0<((1/2:ℝ))^4 := by norm_num
  rw [← he] at hp
  exact pos_of_mul_pos_right hp hscale.le
private theorem interval1 (t : ℝ) (hl : (1/2:ℝ)≤t) (hh : t≤(5/8:ℝ)) :
    0<17920*t^4-97120*t^3+159000*t^2-103500*t+23625 := by
  have hL : 0≤t-(1/2:ℝ) := by linarith
  have hH : 0≤(5/8:ℝ)-t := by linarith
  have he : ((1/8:ℝ))^4*(17920*t^4-97120*t^3+159000*t^2-103500*t+23625) =
      605*((5/8:ℝ)-t)^4*(t-(1/2:ℝ))^0+(2745/2:ℝ)*((5/8:ℝ)-t)^3*(t-(1/2:ℝ))^1+(8925/8:ℝ)*((5/8:ℝ)-t)^2*(t-(1/2:ℝ))^2+(6625/16:ℝ)*((5/8:ℝ)-t)^1*(t-(1/2:ℝ))^3+(1125/16:ℝ)*((5/8:ℝ)-t)^0*(t-(1/2:ℝ))^4 := by ring
  have hp : 0<605*((5/8:ℝ)-t)^4*(t-(1/2:ℝ))^0+(2745/2:ℝ)*((5/8:ℝ)-t)^3*(t-(1/2:ℝ))^1+(8925/8:ℝ)*((5/8:ℝ)-t)^2*(t-(1/2:ℝ))^2+(6625/16:ℝ)*((5/8:ℝ)-t)^1*(t-(1/2:ℝ))^3+(1125/16:ℝ)*((5/8:ℝ)-t)^0*(t-(1/2:ℝ))^4 := by
    by_cases h : t<(5/8:ℝ)
    · have hpos : 0<(5/8:ℝ)-t := by linarith
      positivity
    · have hpos : 0<t-(1/2:ℝ) := by linarith
      positivity
  have hscale : 0<((1/8:ℝ))^4 := by norm_num
  rw [← he] at hp
  exact pos_of_mul_pos_right hp hscale.le
private theorem interval2 (t : ℝ) (hl : (5/8:ℝ)≤t) (hh : t≤(3/4:ℝ)) :
    0<17920*t^4-97120*t^3+159000*t^2-103500*t+23625 := by
  have hL : 0≤t-(5/8:ℝ) := by linarith
  have hH : 0≤(3/4:ℝ)-t := by linarith
  have he : ((1/8:ℝ))^4*(17920*t^4-97120*t^3+159000*t^2-103500*t+23625) =
      (1125/16:ℝ)*((3/4:ℝ)-t)^4*(t-(5/8:ℝ))^0+(2375/16:ℝ)*((3/4:ℝ)-t)^3*(t-(5/8:ℝ))^1+(1275/4:ℝ)*((3/4:ℝ)-t)^2*(t-(5/8:ℝ))^2+(1485/4:ℝ)*((3/4:ℝ)-t)^1*(t-(5/8:ℝ))^3+135*((3/4:ℝ)-t)^0*(t-(5/8:ℝ))^4 := by ring
  have hp : 0<(1125/16:ℝ)*((3/4:ℝ)-t)^4*(t-(5/8:ℝ))^0+(2375/16:ℝ)*((3/4:ℝ)-t)^3*(t-(5/8:ℝ))^1+(1275/4:ℝ)*((3/4:ℝ)-t)^2*(t-(5/8:ℝ))^2+(1485/4:ℝ)*((3/4:ℝ)-t)^1*(t-(5/8:ℝ))^3+135*((3/4:ℝ)-t)^0*(t-(5/8:ℝ))^4 := by
    by_cases h : t<(3/4:ℝ)
    · have hpos : 0<(3/4:ℝ)-t := by linarith
      positivity
    · have hpos : 0<t-(5/8:ℝ) := by linarith
      positivity
  have hscale : 0<((1/8:ℝ))^4 := by norm_num
  rw [← he] at hp
  exact pos_of_mul_pos_right hp hscale.le
private theorem interval3 (t : ℝ) (hl : (3/4:ℝ)≤t) (hh : t≤(7/8:ℝ)) :
    0<17920*t^4-97120*t^3+159000*t^2-103500*t+23625 := by
  have hL : 0≤t-(3/4:ℝ) := by linarith
  have hH : 0≤(7/8:ℝ)-t := by linarith
  have he : ((1/8:ℝ))^4*(17920*t^4-97120*t^3+159000*t^2-103500*t+23625) =
      135*((7/8:ℝ)-t)^4*(t-(3/4:ℝ))^0+(2835/4:ℝ)*((7/8:ℝ)-t)^3*(t-(3/4:ℝ))^1+(5325/4:ℝ)*((7/8:ℝ)-t)^2*(t-(3/4:ℝ))^2+(15865/16:ℝ)*((7/8:ℝ)-t)^1*(t-(3/4:ℝ))^3+(3815/16:ℝ)*((7/8:ℝ)-t)^0*(t-(3/4:ℝ))^4 := by ring
  have hp : 0<135*((7/8:ℝ)-t)^4*(t-(3/4:ℝ))^0+(2835/4:ℝ)*((7/8:ℝ)-t)^3*(t-(3/4:ℝ))^1+(5325/4:ℝ)*((7/8:ℝ)-t)^2*(t-(3/4:ℝ))^2+(15865/16:ℝ)*((7/8:ℝ)-t)^1*(t-(3/4:ℝ))^3+(3815/16:ℝ)*((7/8:ℝ)-t)^0*(t-(3/4:ℝ))^4 := by
    by_cases h : t<(7/8:ℝ)
    · have hpos : 0<(7/8:ℝ)-t := by linarith
      positivity
    · have hpos : 0<t-(3/4:ℝ) := by linarith
      positivity
  have hscale : 0<((1/8:ℝ))^4 := by norm_num
  rw [← he] at hp
  exact pos_of_mul_pos_right hp hscale.le
private theorem interval4 (t : ℝ) (hl : (7/8:ℝ)≤t) (hh : t≤(15/16:ℝ)) :
    0<17920*t^4-97120*t^3+159000*t^2-103500*t+23625 := by
  have hL : 0≤t-(7/8:ℝ) := by linarith
  have hH : 0≤(15/16:ℝ)-t := by linarith
  have he : ((1/16:ℝ))^4*(17920*t^4-97120*t^3+159000*t^2-103500*t+23625) =
      (3815/16:ℝ)*((15/16:ℝ)-t)^4*(t-(7/8:ℝ))^0+(29915/32:ℝ)*((15/16:ℝ)-t)^3*(t-(7/8:ℝ))^1+(84525/64:ℝ)*((15/16:ℝ)-t)^2*(t-(7/8:ℝ))^2+(100125/128:ℝ)*((15/16:ℝ)-t)^1*(t-(7/8:ℝ))^3+(10125/64:ℝ)*((15/16:ℝ)-t)^0*(t-(7/8:ℝ))^4 := by ring
  have hp : 0<(3815/16:ℝ)*((15/16:ℝ)-t)^4*(t-(7/8:ℝ))^0+(29915/32:ℝ)*((15/16:ℝ)-t)^3*(t-(7/8:ℝ))^1+(84525/64:ℝ)*((15/16:ℝ)-t)^2*(t-(7/8:ℝ))^2+(100125/128:ℝ)*((15/16:ℝ)-t)^1*(t-(7/8:ℝ))^3+(10125/64:ℝ)*((15/16:ℝ)-t)^0*(t-(7/8:ℝ))^4 := by
    by_cases h : t<(15/16:ℝ)
    · have hpos : 0<(15/16:ℝ)-t := by linarith
      positivity
    · have hpos : 0<t-(7/8:ℝ) := by linarith
      positivity
  have hscale : 0<((1/16:ℝ))^4 := by norm_num
  rw [← he] at hp
  exact pos_of_mul_pos_right hp hscale.le
private theorem quartic (t : ℝ) (ht : 0≤t) (hT : t≤15/16) :
    0<17920*t^4-97120*t^3+159000*t^2-103500*t+23625 := by
  by_cases h1 : t≤1/2
  · exact interval0 t ht h1
  · by_cases h2 : t≤5/8
    · exact interval1 t (le_of_lt (lt_of_not_ge h1)) h2
    · by_cases h3 : t≤3/4
      · exact interval2 t (le_of_lt (lt_of_not_ge h2)) h3
      · by_cases h4 : t≤7/8
        · exact interval3 t (le_of_lt (lt_of_not_ge h3)) h4
        · exact interval4 t (le_of_lt (lt_of_not_ge h4)) hT

theorem solution (x : ℝ) (hx : 0<x) (hX : x<Real.sqrt 15/4) :
    (1/15+8/225*x^2+32/1125*x^4+256/10125*x^6+3584/151875*x^8 < 1/Real.sqrt (225-240*x^2)) ∧
    (0<17920*x^8-97120*x^6+159000*x^4-103500*x^2+23625) ∧
    (15*(15-16*x^2)/(15-8*x^2)<Real.sqrt (225-240*x^2)) := by
  have hS : 0<Real.sqrt 15 := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ)≤15 by norm_num)
  have hq : x^2<15/16 := by
    have hprod := mul_pos (sub_pos.mpr hX) (show 0<Real.sqrt 15/4+x by positivity)
    nlinarith only [hprod,hs]
  have hD : 0<225-240*x^2 := by linarith
  have hR : 0<Real.sqrt (225-240*x^2) := Real.sqrt_pos.2 hD
  have hR2 := Real.sq_sqrt hD.le
  let A : ℝ := 1/15+8/225*x^2+32/1125*x^4+256/10125*x^6+3584/151875*x^8
  have ha : 0<A := by unfold A; positivity
  have hgap : 1-A^2*(225-240*x^2) = x^10*(57344/84375+229376/759375*x^2+262144/1265625*x^4+1835008/11390625*x^6+205520896/1537734375*x^8) := by
    unfold A
    ring
  have hpos : 0<x^10*(57344/84375+229376/759375*x^2+262144/1265625*x^4+1835008/11390625*x^6+205520896/1537734375*x^8) := by positivity
  have hsq : (A*Real.sqrt (225-240*x^2))^2<1 := by
    rw [mul_pow,hR2]
    rw [← hgap] at hpos
    linarith only [hpos]
  have hlt : A*Real.sqrt (225-240*x^2)<1 := by
    nlinarith [sq_nonneg (A*Real.sqrt (225-240*x^2)-1)]
  refine ⟨(lt_div_iff₀ hR).2 hlt,?_,?_⟩
  · have H := quartic (x^2) (sq_nonneg _) hq.le
    ring_nf at H ⊢
    exact H
  · have hE : 0<15-8*x^2 := by linarith
    have hN : 0<15*(15-16*x^2) := by
      have : 0<15-16*x^2 := by linarith
      positivity
    have hG : (Real.sqrt (225-240*x^2)*(15-8*x^2))^2-(15*(15-16*x^2))^2 =
        64*x^4*(225-240*x^2) := by
      rw [mul_pow,hR2]
      ring
    have hP : 0<64*x^4*(225-240*x^2) := by positivity
    have hP' : 0<Real.sqrt (225-240*x^2)*(15-8*x^2) := by positivity
    have hl : 15*(15-16*x^2)<Real.sqrt (225-240*x^2)*(15-8*x^2) := by
      apply lt_of_not_ge
      intro H
      have hh := mul_nonneg (sub_nonneg.mpr H)
        (show 0≤15*(15-16*x^2)+Real.sqrt (225-240*x^2)*(15-8*x^2) by positivity)
      nlinarith only [hh,hG,hP]
    exact (div_lt_iff₀ hE).2 hl
#print axioms solution
end LeanMathProofs.Range0201_0250.N0201
