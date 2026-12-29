import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic
/- S. Sriwongsa, K. Wiboonton DOI10.7153/mia-2020-23-27,
   Theorem1 p352. Proof via snowflaked components and Minkowski. -/
namespace LeanMathProofs.Range0651_0700.N0674
open Finset Real
open scoped BigOperators
private theorem general {ι : Type*} [Fintype ι] {E : ι→Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (P : ℝ) (hp : 1≤P) (q : ι→ℝ) (hq0 : ∀ i,0<q i) (hq : ∀ i,q i≤P)
    (x y : ∀ i,E i) :
    (∑ i,‖x i+y i‖^(q i))^(1/P)≤(∑ i,‖x i‖^(q i))^(1/P)+(∑ i,‖y i‖^(q i))^(1/P) := by
  let a (i : ι) := ‖x i‖^(q i/P)
  let b (i : ι) := ‖y i‖^(q i/P)
  have hP : 0<P := by linarith
  have ha (i : ι) : 0≤a i := rpow_nonneg (norm_nonneg _) _
  have hb (i : ι) : 0≤b i := rpow_nonneg (norm_nonneg _) _
  have H (i : ι) : ‖x i+y i‖^(q i)≤(a i+b i)^P := by
    have hr : 0≤q i/P := div_nonneg (hq0 i).le hP.le
    have hr1 : q i/P≤1 := (div_le_iff₀ hP).mpr (by simpa using hq i)
    have H1 := rpow_le_rpow (norm_nonneg (x i+y i)) (norm_add_le (x i) (y i)) hr
    have H2 := rpow_add_le_add_rpow (norm_nonneg (x i)) (norm_nonneg (y i)) hr hr1
    have H3 := rpow_le_rpow (rpow_nonneg (norm_nonneg (x i+y i)) _) (H1.trans H2) hP.le
    rw [←rpow_mul (norm_nonneg _),show q i/P*P=q i by field_simp] at H3
    exact H3
  have H1 := rpow_le_rpow (sum_nonneg (fun i _=>rpow_nonneg (norm_nonneg (x i+y i)) _))
    (sum_le_sum (s:=(univ : Finset ι)) (fun i _=>H i)) (one_div_nonneg.mpr hP.le)
  have H2 := Real.Lp_add_le_of_nonneg (univ : Finset ι) hp (fun i _=>ha i) (fun i _=>hb i)
  have Ha : (∑ i,a i^P)=∑ i,‖x i‖^(q i) := by
    apply sum_congr rfl; intro i _
    dsimp [a]; rw [←rpow_mul (norm_nonneg _),show q i/P*P=q i by field_simp]
  have Hb : (∑ i,b i^P)=∑ i,‖y i‖^(q i) := by
    apply sum_congr rfl; intro i _
    dsimp [b]; rw [←rpow_mul (norm_nonneg _),show q i/P*P=q i by field_simp]
  rw [Ha,Hb] at H2
  exact H1.trans H2
noncomputable def gradedGauge {r : ℕ} {E : Fin r→Type*} [∀ i, SeminormedAddCommGroup (E i)]
    (x : ∀ i,E i) := (∑ i,‖x i‖^(2*((r:ℝ)-(i.val:ℝ))))^(1/(2*(r:ℝ)))
theorem solution (r : ℕ) (hr : 0<r) {E : Fin r→Type*} [∀ i, SeminormedAddCommGroup (E i)] (x y : ∀ i,E i) :
    gradedGauge (fun i=>x i+y i)≤gradedGauge x+gradedGauge y := by
  have hP : 1≤2*(r:ℝ) := by
    have h : (1:ℝ)≤r := by exact_mod_cast hr
    linarith
  unfold gradedGauge
  apply general _ hP (fun i=>2*((r:ℝ)-(i.val:ℝ))) _ _ x y
  · intro i
    have h : (i.val:ℝ)<r := by exact_mod_cast i.isLt
    dsimp only
    linarith
  · intro i
    have h : (0:ℝ) ≤ (i.val:ℝ) := by positivity
    dsimp only
    linarith
#print axioms solution
end LeanMathProofs.Range0651_0700.N0674
