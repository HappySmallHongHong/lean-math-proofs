import Mathlib
namespace LeanMathProofs.Range1701_1750.N1704
/- Walsh price index, IMF Export and Import Price Index Manual §1.178
Eq (1.13). Geometric quantity weights, exact reversal and a factor
reversal counterexample distinct from Fisher ideal index. -/
open Finset
noncomputable def basket {ι : Type*} (s : Finset ι) (p q r : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * Real.sqrt (q i*r i)
noncomputable def price {ι : Type*} (s : Finset ι) (p P q Q : ι → ℝ) : ℝ :=
  basket s P q Q / basket s p q Q
noncomputable def value {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i*q i

theorem basket_pos {ι : Type*} (s : Finset ι) (p q Q : ι → ℝ)
    (hne : s.Nonempty) (hp : ∀ i∈s,0<p i) (hq : ∀ i∈s,0<q i)
    (hQ : ∀ i∈s,0<Q i) : 0<basket s p q Q := by
  unfold basket
  exact sum_pos (fun i hi => mul_pos (hp i hi) (Real.sqrt_pos.2 (mul_pos (hq i hi) (hQ i hi)))) hne

theorem basket_symm {ι : Type*} (s : Finset ι) (p q Q : ι → ℝ) :
    basket s p q Q=basket s p Q q := by
  unfold basket
  apply sum_congr rfl
  intro i hi
  rw [mul_comm (q i)]

theorem time_reversal {ι : Type*} (s : Finset ι) (p P q Q : ι → ℝ)
    (hne : s.Nonempty) (hp : ∀ i∈s,0<p i) (hP : ∀ i∈s,0<P i)
    (hq : ∀ i∈s,0<q i) (hQ : ∀ i∈s,0<Q i) :
    price s p P q Q*price s P p Q q=1 := by
  have h1 := ne_of_gt (basket_pos s p q Q hne hp hq hQ)
  have h2 := ne_of_gt (basket_pos s P q Q hne hP hq hQ)
  unfold price
  rw [←basket_symm s p q Q,←basket_symm s P q Q]
  field_simp [h1,h2]

theorem proportional_basket {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (k : ℝ) (hk : 0<k) (hq : ∀ i∈s,0≤q i) :
    basket s p q (fun i => k*q i)=Real.sqrt k*value s p q := by
  unfold basket value
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [show q i*(k*q i)=k*(q i)^2 by ring,Real.sqrt_mul hk.le,Real.sqrt_sq (hq i hi)]
  ring

theorem proportional_quantities {ι : Type*} (s : Finset ι) (p P q : ι → ℝ)
    (k : ℝ) (hk : 0<k) (hq : ∀ i∈s,0≤q i) (h : 0<value s p q) :
    price s p P q (fun i => k*q i)=value s P q/value s p q := by
  unfold price
  rw [proportional_basket s p q k hk hq,proportional_basket s P q k hk hq]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hk),ne_of_gt h]
  ring

theorem factor_reversal_counterexample :
    let s := (univ : Finset (Fin 2))
    let p : Fin 2 → ℝ := fun _ => 1
    let P : Fin 2 → ℝ := fun i => if i=0 then 4 else 9
    let q : Fin 2 → ℝ := fun _ => 1
    let Q : Fin 2 → ℝ := fun i => if i=0 then 4 else 1
    price s p P q Q=17/3 ∧ price s q Q p P=11/5 ∧
    price s p P q Q * price s q Q p P ≠ value s P Q/value s p q := by
  norm_num [price,basket,value,Fin.sum_univ_two]

#print axioms basket_pos
#print axioms basket_symm
#print axioms time_reversal
#print axioms proportional_basket
#print axioms proportional_quantities
#print axioms factor_reversal_counterexample
end LeanMathProofs.Range1701_1750.N1704
