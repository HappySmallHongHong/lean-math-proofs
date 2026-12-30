import Mathlib

/- EstradaSpectralBipartivityRatio — Estrada Rodríguez-Velázquez cond-mat/0504729 Eq4 and K_N spectrum p5–6
Three-vertex actual adjacency spectra with independent eigenvector matrices, normalized even exponential/cosh bipartivity score: symmetric path unity and triangle strict below1 and above1/2. No global graph-spectrum classification.
https://arxiv.org/pdf/cond-mat/0504729 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1877
def beta (x y z : ℝ) := (Real.cosh x+Real.cosh y+Real.cosh z)/(Real.exp x+Real.exp y+Real.exp z)
theorem lower (x y z : ℝ) : 1/2 < beta x y z := by
 unfold beta
 have hD : 0 < Real.exp x+Real.exp y+Real.exp z := by positivity
 rw [lt_div_iff₀ hD]
 rw [Real.cosh_eq,Real.cosh_eq,Real.cosh_eq]
 linarith [Real.exp_pos (-x),Real.exp_pos (-y),Real.exp_pos (-z)]
theorem symmetric_spectrum (x : ℝ) : beta x (-x) 0=1 := by
 unfold beta
 rw [Real.cosh_eq,Real.cosh_eq,Real.cosh_eq]
 rw [neg_neg]; norm_num [Real.exp_zero]
 have hD : 0 < Real.exp x+Real.exp (-x)+1 := by positivity
 field_simp [ne_of_gt hD]; ring
theorem exp_gap (q : ℝ) (hq : 1 < q) :
 (q^2+1/q^2)/2+(1/q+q)/2+(1/q+q)/2 < q^2+1/q+1/q := by
 have hpos : 0 < q := by linarith
 have hq1 : 0 < q-1 := by linarith
 have h : 0 < (q-1)^3*(q+1)/(2*q^2) := by positivity
 have he : q^2+1/q+1/q-((q^2+1/q^2)/2+(1/q+q)/2+(1/q+q)/2)=(q-1)^3*(q+1)/(2*q^2) := by
   field_simp [ne_of_gt hpos]; ring
 linarith
theorem triangle_ratio : beta 2 (-1) (-1) < 1 := by
 have he : 1 < Real.exp 1 := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show (0:ℝ) < 1 by norm_num)
 have hneg : Real.exp (-1)=1/Real.exp 1 := by rw [Real.exp_neg]; ring
 have h2 : Real.exp 2=(Real.exp 1)^2 := by rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]; ring
 have hm2 : Real.exp (-2)=1/(Real.exp 1)^2 := by rw [show (-2:ℝ)= -(2:ℝ) by norm_num, Real.exp_neg,h2]; ring
 unfold beta
 have hD : 0 < Real.exp 2+Real.exp (-1)+Real.exp (-1) := by positivity
 rw [div_lt_iff₀ hD]
 simp only [Real.cosh_eq,neg_neg,one_mul,h2,hm2,hneg]
 exact exp_gap _ he
def v3 (a b c : ℝ) (i : Fin 3) : ℝ := if i.val=0 then a else if i.val=1 then b else c
def tri : Matrix (Fin 3) (Fin 3) ℝ := fun i j=>if i.val=j.val then 0 else 1
def path : Matrix (Fin 3) (Fin 3) ℝ := fun i j=>if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0
def eig (A : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3→ℝ) (l : ℝ) :=
 ∀ i, (A.mulVec u) i=l*u i
theorem triangle_eigenvectors : eig tri (v3 1 1 1) 2 ∧ eig tri (v3 1 (-1) 0) (-1) ∧ eig tri (v3 1 0 (-1)) (-1) := by
 refine ⟨?_,?_,?_⟩ <;> intro i <;> fin_cases i <;>
  simp only [tri,Matrix.mulVec,dotProduct,Fin.sum_univ_three,v3] <;> norm_num
theorem path_eigenvectors : eig path (v3 1 (Real.sqrt 2) 1) (Real.sqrt 2) ∧ eig path (v3 1 (-Real.sqrt 2) 1) (-Real.sqrt 2) ∧ eig path (v3 1 0 (-1)) 0 := by
 have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
 refine ⟨?_,?_,?_⟩ <;> intro i <;> fin_cases i <;>
  simp only [path,Matrix.mulVec,dotProduct,Fin.sum_univ_three,v3] <;> norm_num [hs]
def cols (u v w : Fin 3→ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
 fun i j=>if j.val=0 then u i else if j.val=1 then v i else w i
theorem actual_basis_determinants :
 (cols (v3 1 1 1) (v3 1 (-1) 0) (v3 1 0 (-1))).det=3 ∧
 (cols (v3 1 (Real.sqrt 2) 1) (v3 1 (-Real.sqrt 2) 1) (v3 1 0 (-1))).det=4*Real.sqrt 2 := by
 have h0 : (0:Fin 3).val=0 := rfl
 have h1 : (1:Fin 3).val=1 := rfl
 have h2 : (2:Fin 3).val=2 := rfl
 norm_num [Matrix.det_fin_three,cols,v3,h0,h1,h2]
 ring
#print axioms actual_basis_determinants
#print axioms exp_gap
#print axioms lower
#print axioms symmetric_spectrum
#print axioms triangle_ratio
#print axioms triangle_eigenvectors
#print axioms path_eigenvectors
end LeanMathProofs.Range1851_1900.N1877
