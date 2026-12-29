import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
noncomputable section
namespace LeanMathProofs.Range1401_1450.N1437

def fit {ι : Type*} (S : Finset ι) (w y : ι → ℝ) :=
  (∑ j ∈ S, w j * y j)/(∑ j ∈ S, w j)
def leverage {ι : Type*} (S : Finset ι) (w : ι → ℝ) (i : ι) :=
  w i/(∑ j ∈ S, w j)

theorem exact_loo {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w y : ι → ℝ) (i : ι) (hi : i ∈ S)
    (hw : 0 < w i) (hrest : 0 < ∑ j ∈ S.erase i, w j) :
    0 < leverage S w i ∧ leverage S w i < 1 ∧
    y i-fit (S.erase i) w y=(y i-fit S w y)/(1-leverage S w i) := by
  have hW : (∑ j ∈ S, w j)=(∑ j ∈ S.erase i, w j)+w i := (Finset.sum_erase_add S w hi).symm
  have hY : (∑ j ∈ S, w j*y j)=(∑ j ∈ S.erase i, w j*y j)+w i*y i :=
    (Finset.sum_erase_add S (fun j => w j*y j) hi).symm
  have hsum : 0 < ∑ j ∈ S, w j := by rw [hW]; positivity
  have hl : 0 < leverage S w i := div_pos hw hsum
  have hu : leverage S w i < 1 := (div_lt_iff₀ hsum).2 (by linarith)
  have hsub : 1-leverage S w i ≠ 0 := by linarith
  refine ⟨hl,hu,?_⟩
  apply (eq_div_iff hsub).2
  unfold fit leverage
  have hrestW : (∑ j ∈ S.erase i, w j)=(∑ j ∈ S,w j)-w i := by linarith
  have hrestY : (∑ j ∈ S.erase i,w j*y j)=(∑ j ∈ S,w j*y j)-w i*y i := by linarith
  rw [hrestW,hrestY]
  have hd : (∑ j ∈ S,w j)-w i ≠ 0 := by linarith
  field_simp [hd,ne_of_gt hsum]
  ring

theorem strict_training_shrinkage {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w y : ι → ℝ) (i : ι) (hi : i ∈ S)
    (hw : 0 < w i) (hrest : 0 < ∑ j ∈ S.erase i, w j)
    (hne : y i ≠ fit (S.erase i) w y) :
    |y i-fit S w y| < |y i-fit (S.erase i) w y| := by
  obtain ⟨hl,hu,he⟩ := exact_loo S w y i hi hw hrest
  have hfac : 0<1-leverage S w i := by linarith
  have hr : y i-fit S w y=(y i-fit (S.erase i) w y)*(1-leverage S w i) :=
    ((eq_div_iff (ne_of_gt hfac)).1 he).symm
  rw [hr,abs_mul,abs_of_pos hfac]
  exact mul_lt_of_lt_one_right (abs_pos.mpr (sub_ne_zero.mpr hne)) (by linarith)

theorem summed_loo {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι → ι → ℝ) (y : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i i)
    (hrest : ∀ i ∈ S, 0 < ∑ j ∈ S.erase i, w i j) :
    (∑ i ∈ S, (y i-fit (S.erase i) (w i) y)^2) =
      (∑ i ∈ S, ((y i-fit S (w i) y)/(1-leverage S (w i) i))^2) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [(exact_loo S (w i) y i hi (hw i hi) (hrest i hi)).2.2]

theorem three_point_witness :
    fit ({0,1,2}:Finset ℕ) (fun _ => 1) (fun i => 4*(i:ℝ))=4 ∧
    fit (({0,1,2}:Finset ℕ).erase 0) (fun _ => 1) (fun i => 4*(i:ℝ))=6 ∧
    leverage ({0,1,2}:Finset ℕ) (fun _ => 1) 0=1/3 := by
  norm_num [fit,leverage,Finset.sum_insert]

theorem zero_rest_contrast :
    leverage ({0}:Finset ℕ) (fun _ => 1) 0=1 ∧
    (∑ _j ∈ ({0}:Finset ℕ).erase 0, (1:ℝ))=0 := by
  norm_num [leverage]

#print axioms exact_loo
#print axioms strict_training_shrinkage
#print axioms summed_loo
#print axioms three_point_witness
#print axioms zero_rest_contrast
end LeanMathProofs.Range1401_1450.N1437
