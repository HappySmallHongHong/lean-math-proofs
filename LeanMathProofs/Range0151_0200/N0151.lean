import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace LeanMathProofs.Range0151_0200.N0151
noncomputable def objective (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i)/(n:ℝ) + Real.sqrt (∑ i, x i*(1-x i))
/-- Crux Mathematicorum 52(7), September 2026, p.346, Problem 5169.
The bound is sharp and the second conjunct gives an attaining tuple. -/
theorem crux5169 (n : ℕ) (hn : 3≤n) :
    (∀ x : Fin n → ℝ, (∀ i, 0≤x i ∧ x i≤1) →
      objective n x ≤ (1+Real.sqrt ((n:ℝ)+1))/2) ∧
    (∃ x : Fin n → ℝ, (∀ i, 0≤x i ∧ x i≤1) ∧
      objective n x=(1+Real.sqrt ((n:ℝ)+1))/2) := by
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let H := Real.sqrt ((n:ℝ)+1)
  have hH0 : 0<H := Real.sqrt_pos.2 (by positivity)
  have hH2 : H^2=(n:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hH1 : 1≤H := by nlinarith
  constructor
  · intro x hx
    let m := ∑ i, x i
    let u := ∑ i, x i^2
    let q := ∑ i, x i*(1-x i)
    let r := Real.sqrt q
    have hq0 : 0≤q := Finset.sum_nonneg (fun i _ => mul_nonneg (hx i).1 (sub_nonneg.mpr (hx i).2))
    have hr0 : 0≤r := Real.sqrt_nonneg _
    have hr2 : r^2=q := Real.sq_sqrt hq0
    have hC : m^2 ≤ (n:ℝ)*u := by
      have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => (1:ℝ)) x
      simpa [m,u] using hh
    have hq : q=m-u := by
      dsimp only [q,m,u]
      simp_rw [mul_sub,mul_one,←pow_two,Finset.sum_sub_distrib]
    have hb : (2*m-n)^2+4*(n:ℝ)*r^2≤(n:ℝ)^2 := by
      rw [hr2,hq]
      nlinarith [hC]
    have hc := mul_nonneg hnpos.le (sq_nonneg (2*m-(n:ℝ)-2*r))
    have hd := mul_le_mul_of_nonneg_left hb (show 0≤(n:ℝ)+1 by positivity)
    have he : (2*m-n+2*(n:ℝ)*r)^2 ≤ ((n:ℝ)*H)^2 := by
      rw [mul_pow,hH2]
      nlinarith [hc,hd]
    have hh : 2*m-n+2*(n:ℝ)*r≤(n:ℝ)*H := by
      by_contra! hh
      have hpos : 0<(n:ℝ)*H := mul_pos hnpos hH0
      have hmul := mul_pos (show 0<2*m-n+2*(n:ℝ)*r-(n:ℝ)*H by linarith)
        (show 0<2*m-n+2*(n:ℝ)*r+(n:ℝ)*H by linarith)
      nlinarith
    change m/(n:ℝ)+r≤(1+H)/2
    have hm : (n:ℝ)*(m/(n:ℝ))=m := by field_simp
    apply (le_of_mul_le_mul_left _ hnpos)
    nlinarith
  · let c := (1+1/H)/2
    have hc0 : 0≤c := by dsimp [c]; positivity
    have hc1 : c≤1 := by
      have hi : 1/H≤1 := (div_le_iff₀ hH0).mpr (by linarith)
      dsimp [c]; linarith
    refine ⟨fun _ => c,fun _ => ⟨hc0,hc1⟩,?_⟩
    have he : (n:ℝ)*c*(1-c)=((n:ℝ)/(2*H))^2 := by
      dsimp only [c]
      field_simp
      nlinarith [congrArg (fun t : ℝ => (n:ℝ)*t) hH2]
    have hr : Real.sqrt ((n:ℝ)*c*(1-c))=(n:ℝ)/(2*H) := by
      apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg (mul_nonneg hnpos.le hc0) (sub_nonneg.mpr hc1)) (by positivity)).mpr he
    unfold objective
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←mul_assoc,hr]
    have hh : (n:ℝ)*c/(n:ℝ)=c := by field_simp
    rw [hh]
    change c+(n:ℝ)/(2*H)=(1+H)/2
    dsimp only [c]
    field_simp
    nlinarith
#print axioms crux5169
end LeanMathProofs.Range0151_0200.N0151
