import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Marín, Rivas-Gervilla, Sánchez, Yager, Specificity Measures and
Referential Success, properties 2.4–2.6; two-object universe.
https://digibug.ugr.es/bitstream/handle/10481/109204/specificityMeasuresandReferentialSuccess.pdf?isAllowed=y&sequence=1#page=5 .
The three stated laws do NOT imply Proposition 3.1. Target permutation
equivariance suffices; a concrete asymmetric scoring model proves failure
without it. -/
namespace LeanMathProofs.Range0451_0500.N0494
abbrev F := {x : ℝ×ℝ // (0≤x.1∧x.1≤1)∧(0≤x.2∧x.2≤1)}
def grade (a : F) (i : Bool) := if i then a.val.1 else a.val.2
def singleton (a : F) (i : Bool) := grade a i=1 ∧ grade a (!i)=0
structure RS where
  R : F→Bool→ℝ
  range : ∀ a i,0≤R a i∧R a i≤1
  top : ∀ a i,R a i=1↔singleton a i
  zero : ∀ a i,grade a i=0→R a i=0
  mono : ∀ a b i,grade b i≤grade a i→grade a (!i)≤grade b (!i)→R b i≤R a i
def swap (a : F) : F := ⟨(a.val.2,a.val.1),⟨a.property.2,a.property.1⟩⟩
theorem rankWithSym (S : RS) (h : ∀ a,S.R (swap a) true=S.R a false)
    (a : F) (ha : a.val.2≤a.val.1) : S.R a false≤S.R a true := by
  rw [← h a]
  apply S.mono a (swap a) true <;> simpa [grade,swap] using ha
noncomputable def model : RS where
  R := fun a i=>if i then a.val.1*(1-a.val.2) else a.val.2^2*(1-a.val.1)
  range := by
    intro a i; have hx:=a.property.1; have hy:=a.property.2
    cases i <;> simp only [Bool.false_eq_true,if_false,if_true]
    · have hsq : a.val.2^2≤1 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
      constructor
      · exact mul_nonneg (sq_nonneg _) (by linarith)
      · nlinarith [mul_nonneg (sq_nonneg a.val.2) hx.1]
    · constructor
      · exact mul_nonneg hx.1 (by linarith)
      · nlinarith [mul_nonneg hx.1 hy.1]
  top := by
    intro a i; have hx:=a.property.1; have hy:=a.property.2
    cases i <;> simp only [singleton,grade,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true]
    · constructor
      · intro h
        have hsq : a.val.2^2≤1 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
        have hb : a.val.2^2 * (1-a.val.1)≤a.val.2^2 :=
          mul_le_of_le_one_right (sq_nonneg _) (by linarith)
        have he : a.val.2=1 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
        rw [he] at h
        exact ⟨he,by norm_num at h; linarith⟩
      · rintro ⟨h,k⟩; rw [h,k]; norm_num
    · constructor
      · intro h
        have hb := mul_le_of_le_one_right hx.1 (show 1-a.val.2≤1 by linarith)
        have he : a.val.1=1 := by linarith
        rw [he] at h
        exact ⟨he,by linarith⟩
      · rintro ⟨h,k⟩; rw [h,k]; norm_num
  zero := by intro a i h; cases i <;> simp [grade] at h <;> simp [h]
  mono := by
    intro a b i h k
    have hx:=a.property.1; have hy:=a.property.2
    have bx:=b.property.1; have byy:=b.property.2
    cases i <;> simp [grade] at h k ⊢
    · have hs : b.val.2^2≤a.val.2^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hy.1 byy.1)]
      exact mul_le_mul hs (by linarith) (by linarith [bx.2]) (sq_nonneg _)
    · exact mul_le_mul h (by linarith) (by linarith [byy.2]) hx.1
noncomputable def witness : F := ⟨(1/2,3/5),by norm_num⟩
theorem rankFails : grade witness true<grade witness false ∧ model.R witness false<model.R witness true := by
  norm_num [grade,witness,model]
#print axioms rankWithSym
#print axioms model
#print axioms rankFails
end LeanMathProofs.Range0451_0500.N0494
