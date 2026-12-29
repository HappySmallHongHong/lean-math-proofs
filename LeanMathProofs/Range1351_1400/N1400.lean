import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Polynomial.Derivative
namespace LeanMathProofs.Range1351_1400.N1400
open Polynomial
-- INTEGERS 26 (2026), A82 Proposition 1 Taylor residue and unique lift.
theorem taylor (g : ℤ[X]) (r h : ℤ) :
    ∃ q:ℤ,g.eval (r+h)=g.eval r+h*g.derivative.eval r+h^2*q := by
  induction g using Polynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add f g hf hg =>
    obtain ⟨u,hu⟩:=hf
    obtain ⟨v,hv⟩:=hg
    refine ⟨u+v,?_⟩
    simp only [eval_add,derivative_add]
    linarith
  | monomial n a ih =>
    obtain ⟨q,hq⟩:=ih
    let f:ℤ[X] := C a*X^n
    change f.eval (r+h)=f.eval r+h*f.derivative.eval r+h^2*q at hq
    rw [pow_succ,←mul_assoc]
    change ∃ q:ℤ,(f*X).eval (r+h)=(f*X).eval r+h*(f*X).derivative.eval r+h^2*q
    refine ⟨q*(r+h)+f.derivative.eval r,?_⟩
    simp only [eval_mul,derivative_mul,derivative_X,eval_X,eval_add,eval_one,mul_one]
    linear_combination (r+h)*hq
theorem solution (p : ℕ) [Fact (Nat.Prime p)] (g : ℤ[X]) (r : ℤ)
    (hroot : (p:ℤ)∣g.eval r) (hder : ¬ (p:ℤ)∣g.derivative.eval r) (u v : ℤ)
    (hu : (p:ℤ)^2∣g.eval (r+(p:ℤ)*u))
    (hv : (p:ℤ)^2∣g.eval (r+(p:ℤ)*v)) :
    (p:ℤ)∣u-v := by
  obtain ⟨q,hq⟩:=hroot
  obtain ⟨l,hl⟩:=taylor g r ((p:ℤ)*u)
  obtain ⟨m,hm⟩:=taylor g r ((p:ℤ)*v)
  obtain ⟨a,ha⟩:=hu
  obtain ⟨b,hb⟩:=hv
  have hp0 : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have H1 : (p:ℤ)*(q+u*g.derivative.eval r+(p:ℤ)*u^2*l-(p:ℤ)*a)=0 := by
    rw [hq] at hl
    nlinarith
  have H2 : (p:ℤ)*(q+v*g.derivative.eval r+(p:ℤ)*v^2*m-(p:ℤ)*b)=0 := by
    rw [hq] at hm
    nlinarith
  have hD : (p:ℤ)∣(u-v)*g.derivative.eval r := by
    refine ⟨a-b-u^2*l+v^2*m,?_⟩
    linear_combination (mul_eq_zero.mp H1).resolve_left hp0 - (mul_eq_zero.mp H2).resolve_left hp0
  have hp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime p)
  exact (hp.dvd_mul.mp hD).resolve_right hder
theorem count (p : ℕ) [Fact (Nat.Prime p)] (g : ℤ[X]) (r : ℤ)
    (h : ¬ ((p:ℤ)∣g.eval r ∧ (p:ℤ)∣g.derivative.eval r)) :
    ((Finset.range p).filter (fun k : ℕ => (p:ℤ)^2 ∣ g.eval (r+(p:ℤ)*(k:ℤ)))).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro u hu v hv
  have hu' := Finset.mem_filter.mp hu
  have hv' := Finset.mem_filter.mp hv
  have hroot : (p:ℤ)∣g.eval r := by
    obtain ⟨q,hq⟩:=taylor g r ((p:ℤ)*(u:ℤ))
    obtain ⟨z,hz⟩:=hu'.2
    refine ⟨(p:ℤ)*z-(u:ℤ)*g.derivative.eval r-(p:ℤ)*(u:ℤ)^2*q,?_⟩
    linear_combination hz-hq
  have hd : ¬(p:ℤ)∣g.derivative.eval r := fun hd=>h ⟨hroot,hd⟩
  have hdiv := solution p g r hroot hd (u:ℤ) (v:ℤ) hu'.2 hv'.2
  have hpu : u<p := Finset.mem_range.mp hu'.1
  have hpv : v<p := Finset.mem_range.mp hv'.1
  have hb : |(u:ℤ)-(v:ℤ)| < (p:ℤ) := by apply abs_lt.mpr; omega
  have H : (u:ℤ)-(v:ℤ)=0 := by
    by_contra hne
    have hd' : p ∣ ((u:ℤ)-(v:ℤ)).natAbs := Int.natCast_dvd.mp hdiv
    have hb' : ((u:ℤ)-(v:ℤ)).natAbs<p := by omega
    have hpos : 0<((u:ℤ)-(v:ℤ)).natAbs := by omega
    exact (not_le_of_gt hb') (Nat.le_of_dvd hpos hd')
  omega
#print axioms count
#print axioms taylor
#print axioms solution
end LeanMathProofs.Range1351_1400.N1400
